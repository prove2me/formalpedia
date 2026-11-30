-- Prove2me | solution 1 for MetricTesting.Characterization.lazy_permutation_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:57:08.077049+00:00
-- url     : https://prove2.me/submissions/5b55df1d-e654-4bdf-8fa2-f91760b1fc1d

import Definitions.hex_a1.hex_6a.Def_MetricTesting_Characterization_sampling

set_option autoImplicit false

noncomputable section

open MeasureTheory MetricTesting.Characterization

section L31sec

attribute [local instance] Classical.propDecidable Classical.decEq

namespace L31

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    refine List.nodup_cons.mpr ⟨?_, nodup_eraseDups _⟩
    rw [List.mem_eraseDups, List.mem_filter]; simp
termination_by l.length

theorem eraseDups_of_nodup {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α), l.Nodup → l.eraseDups = l
  | [], _ => by simp
  | a :: as, h => by
    rw [List.eraseDups_cons]
    have h' := List.nodup_cons.mp h
    have hf : (as.filter fun b => !b == a) = as := by
      rw [List.filter_eq_self]; intro b hb; simp; rintro rfl; exact h'.1 hb
    rw [hf, eraseDups_of_nodup as h'.2]

theorem eraseDups_append_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l1 l2 : List α) :
    (l1.eraseDups ++ l2).eraseDups = (l1 ++ l2).eraseDups := by
  rw [List.eraseDups_append, List.eraseDups_append, eraseDups_of_nodup _ (nodup_eraseDups _)]
  congr 2
  simp only [List.removeAll]
  apply List.filter_congr; intro x _; simp

theorem eraseDups_prefix {α : Type} [BEq α] [LawfulBEq α] (l1 l2 : List α) :
    l1.eraseDups <+: (l1 ++ l2).eraseDups := by
  rw [List.eraseDups_append]; exact List.prefix_append _ _

variable {Λ : Set NNReal} {n : ℕ}

theorem run_succ (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (t : ℕ) :
    run T O (t+1) = (match (run T O t).decision with
      | some _ => run T O t
      | none => match T (run T O t).history with
        | .inl b => ⟨(run T O t).history, some b⟩
        | .inr e => ⟨(run T O t).history ++ [(e, O (run T O t).history e)], none⟩) := by
  rfl

theorem run_congr (T : DecisionTree Λ n) (O1 O2 : History Λ n → Edge n → Λ) (t : ℕ)
    (h : ∀ s < t, ∀ e, (run T O1 s).decision = none → T (run T O1 s).history = .inr e →
      O1 (run T O1 s).history e = O2 (run T O1 s).history e) :
    run T O1 t = run T O2 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' := ih (fun s hs => h s (Nat.lt_succ_of_lt hs))
    rw [run_succ, run_succ, ← ih']
    cases hd : (run T O1 t).decision with
    | some b => rfl
    | none =>
      cases hT : T (run T O1 t).history with
      | inl b => rfl
      | inr e => simp only [h t (Nat.lt_succ_self t) e hd hT]

theorem hist_prefix_succ (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (t : ℕ) :
    (run T O t).history <+: (run T O (t+1)).history := by
  rw [run_succ]
  cases hd : (run T O t).decision with
  | some b => exact List.prefix_refl _
  | none =>
    cases hT : T (run T O t).history with
    | inl b => exact List.prefix_refl _
    | inr e => exact List.prefix_append _ _

theorem hist_prefix (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) {s t : ℕ} (hst : s ≤ t) :
    (run T O s).history <+: (run T O t).history := by
  induction hst with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (hist_prefix_succ T O _)

theorem touched_prefix {h1 h2 : History Λ n} (hp : h1 <+: h2) : touched h1 <+: touched h2 := by
  obtain ⟨h3, rfl⟩ := hp
  unfold touched
  rw [List.flatMap_append]
  exact eraseDups_prefix _ _

theorem touched_append (h : History Λ n) (e : Edge n) (v : Λ) :
    touched (h ++ [(e, v)]) = exposure h e := by
  unfold exposure touched
  rw [List.flatMap_append, eraseDups_append_eraseDups]
  simp

theorem touched_nodup (h : History Λ n) : (touched h).Nodup := nodup_eraseDups _

theorem exposure_nodup (h : History Λ n) (e : Edge n) : (exposure h e).Nodup := nodup_eraseDups _

theorem mem_exposure (h : History Λ n) (e : Edge n) (v : Fin n) (hv : v ∈ e.1) :
    v ∈ exposure h e := by
  unfold exposure; rw [List.mem_eraseDups]; simp [hv]


theorem exists_max_len (R : ℕ → RunState Λ n) (r : ℕ)
    (hb : ∀ s, (touched (R s).history).length ≤ r) :
    ∃ t, ∀ s, (touched (R s).history).length ≤ (touched (R t).history).length := by
  have hP : ∃ m, ∀ s, (touched (R s).history).length ≤ m := ⟨r, hb⟩
  rcases hm : Nat.find hP with _ | k
  · refine ⟨0, fun s => ?_⟩
    have := Nat.find_spec hP s; rw [hm] at this; omega
  · have hk : ¬ ∀ s, (touched (R s).history).length ≤ k :=
      Nat.find_min hP (by rw [hm]; omega)
    push Not at hk
    obtain ⟨t, ht⟩ := hk
    refine ⟨t, fun s => ?_⟩
    have := Nat.find_spec hP s; rw [hm] at this; omega

/-- The eventual (maximal) touched list of a trajectory. -/
def limT (R : ℕ → RunState Λ n) : List (Fin n) :=
  if h : ∃ t, ∀ s, (touched (R s).history).length ≤ (touched (R t).history).length
  then touched (R (Nat.find h)).history else []

theorem limT_nodup (R : ℕ → RunState Λ n) : (limT R).Nodup := by
  unfold limT; split_ifs
  · exact touched_nodup _
  · exact List.nodup_nil

theorem prefix_limT (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (r : ℕ)
    (hb : ∀ s, (touched (run T O s).history).length ≤ r) (s : ℕ) :
    touched (run T O s).history <+: limT (run T O) := by
  have h := exists_max_len (run T O) r hb
  unfold limT; rw [dif_pos h]
  have ht := Nat.find_spec h
  rcases le_total s (Nat.find h) with hs | hs
  · exact touched_prefix (hist_prefix T O hs)
  · have p := touched_prefix (hist_prefix T O hs)
    have := p.eq_of_length (le_antisymm p.length_le (ht s))
    rw [this]

theorem limT_length (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (r : ℕ)
    (hb : ∀ s, (touched (run T O s).history).length ≤ r) :
    (limT (run T O)).length ≤ r := by
  have h := exists_max_len (run T O) r hb
  unfold limT; rw [dif_pos h]; exact hb _

def padList (n : ℕ) (τ : List (Fin n)) : List (Fin n) := (τ ++ List.finRange n).eraseDups

theorem padList_nodup (τ : List (Fin n)) : (padList n τ).Nodup := nodup_eraseDups _

theorem padList_length (τ : List (Fin n)) : (padList n τ).length = n := by
  have h1 : (padList n τ).toFinset = Finset.univ := by
    ext x; simp [padList]
  rw [← List.toFinset_card_of_nodup (padList_nodup τ), h1, Finset.card_univ, Fintype.card_fin]

theorem padList_prefix (τ : List (Fin n)) (hτ : τ.Nodup) : τ <+: padList n τ := by
  unfold padList; rw [List.eraseDups_append, eraseDups_of_nodup _ hτ]
  exact List.prefix_append _ _

def pad {r : ℕ} (hr : r ≤ n) (τ : List (Fin n)) : Fin r ↪ Fin n :=
  ⟨fun i => (padList n τ)[i.1]'(by rw [padList_length]; omega), by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff (padList_nodup τ)).mp hij)⟩

theorem take_ofFn_pad {r : ℕ} (hr : r ≤ n) (τ : List (Fin n)) (hτ : τ.Nodup)
    (hlen : τ.length ≤ r) : (List.ofFn (pad hr τ)).take τ.length = τ := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_ofFn]
    simp only [pad]
    exact ((padList_prefix τ hτ).getElem h2).symm

theorem lazy_answer (hΛ : Λ.Nonempty) {r : ℕ} (D : Array Λ n) (f : Fin r ↪ Fin n)
    (σ : Equiv.Perm (Fin n)) (h : History Λ n) (e : Edge n)
    (hG : (List.ofFn f).take (exposure h e).length = (exposure h e).map σ) :
    lazyOracle hΛ D f h e = restrictArray D σ.toEmbedding e := by
  have key : ∀ v ∈ e.1, (List.ofFn f)[(exposure h e).idxOf v]? = some (σ v) := by
    intro v hv
    have hv' := mem_exposure h e v hv
    have hi : (exposure h e).idxOf v < (exposure h e).length := List.idxOf_lt_length_iff.mpr hv'
    rw [← List.getElem?_take_of_lt hi, hG, List.getElem?_map, List.getElem?_eq_getElem hi,
      List.getElem_idxOf]
    rfl
  have himg : (e.1.sort (· ≤ ·)).filterMap
      (fun v => (List.ofFn f)[(exposure h e).idxOf v]?) = (e.1.sort (· ≤ ·)).map σ := by
    rw [← List.filterMap_eq_map]
    apply List.filterMap_congr
    intro v hv
    rw [key v ((Finset.mem_sort _).mp hv)]; rfl
  have hset : ((e.1.sort (· ≤ ·)).map σ).toFinset = (edgeMap σ.toEmbedding e).1 := by
    ext x; simp only [edgeMap, List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_map,
      Equiv.coe_toEmbedding]
  have hc : ((e.1.sort (· ≤ ·)).map σ).toFinset.card = 2 := by rw [hset]; exact (edgeMap _ e).2
  unfold lazyOracle
  simp only [himg]
  rw [dif_pos hc]
  unfold restrictArray
  congr 1
  exact Subtype.ext hset


theorem hist_succ_query (T : DecisionTree Λ n) (O : History Λ n → Edge n → Λ) (s : ℕ) (e : Edge n)
    (hd : (run T O s).decision = none) (hT : T (run T O s).history = .inr e) :
    (run T O (s+1)).history = (run T O s).history ++ [(e, O (run T O s).history e)] := by
  rw [run_succ]; simp only [hd, hT]

/-- If along the run with oracle `O1` the lazy oracle and the fixed permuted oracle agree
on the exposure lists, the two runs coincide. -/
theorem run_eq_of_good (hΛ : Λ.Nonempty) {r : ℕ} (D : Array Λ n) (f : Fin r ↪ Fin n)
    (σ : Equiv.Perm (Fin n)) (T : DecisionTree Λ n) (O1 : History Λ n → Edge n → Λ)
    (hO1 : O1 = lazyOracle hΛ D f ∨ O1 = fun _ => restrictArray D σ.toEmbedding)
    (hG : ∀ t, (List.ofFn f).take (touched (run T O1 t).history).length =
      (touched (run T O1 t).history).map σ) (t : ℕ) :
    run T (lazyOracle hΛ D f) t = run T (fun _ => restrictArray D σ.toEmbedding) t := by
  have key : ∀ s, ∀ e, (run T O1 s).decision = none → T (run T O1 s).history = .inr e →
      lazyOracle hΛ D f (run T O1 s).history e =
        restrictArray D σ.toEmbedding e := by
    intro s e hd hT
    apply lazy_answer
    have := hG (s+1)
    rw [hist_succ_query T O1 s e hd hT, touched_append] at this
    exact this
  rcases hO1 with rfl | rfl
  · exact run_congr T _ _ t (fun s _ e hd hT => key s e hd hT)
  · exact (run_congr T _ _ t (fun s _ e hd hT => (key s e hd hT).symm)).symm

theorem good_pad {r : ℕ} (hr : r ≤ n) (σ : Equiv.Perm (Fin n)) (τ l : List (Fin n))
    (hτ : τ.Nodup) (hlen : τ.length ≤ r) (hp : l <+: τ) :
    (List.ofFn ((pad hr τ).trans σ.toEmbedding)).take l.length = l.map σ := by
  have h1 : List.ofFn ((pad hr τ).trans σ.toEmbedding) = (List.ofFn (pad hr τ)).map σ := by
    rw [List.map_ofFn]; rfl
  have hl : l.length ≤ τ.length := hp.length_le
  rw [h1, ← List.map_take]
  congr 1
  calc (List.ofFn (pad hr τ)).take l.length
        = ((List.ofFn (pad hr τ)).take τ.length).take l.length := by
          rw [List.take_take, min_eq_left hl]
    _ = τ.take l.length := by rw [take_ofFn_pad hr τ hτ hlen]
    _ = l := (List.prefix_iff_eq_take.mp hp).symm

theorem card_fiber_mul {r : ℕ} (L f : Fin r ↪ Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => L.trans σ.toEmbedding = f).card *
      Fintype.card (Fin r ↪ Fin n) = Fintype.card (Equiv.Perm (Fin n)) := by
  have hall : ∀ f' : Fin r ↪ Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => L.trans σ.toEmbedding = f').card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => L.trans σ.toEmbedding = f).card := by
    intro f'
    have := Equiv.Perm.isMultiplyPretransitive (Fin n) r
    obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin n)) f f'
    apply Finset.card_bij' (fun σ _ => π⁻¹ * σ) (fun σ _ => π * σ)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [← hπ] at hσ
      ext i
      have := congrArg (fun g : Fin r ↪ Fin n => g i) hσ
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding,
        Function.Embedding.smul_apply, Equiv.Perm.smul_def] at this
      simp [Equiv.Perm.mul_apply, this]
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [← hπ]
      ext i
      have := congrArg (fun g : Fin r ↪ Fin n => g i) hσ
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
      simp [Equiv.Perm.mul_apply, this]
    · intro σ _; simp
    · intro σ _; simp
  rw [Finset.card_univ.symm.trans (Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) => L.trans σ.toEmbedding) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)))]
  rw [Finset.sum_congr rfl (fun f' _ => hall f'), Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_comm]


theorem ennreal_frac (a b c : ℕ) (h : a * b = c) (hc : c ≠ 0) :
    (a : ENNReal) * (c : ENNReal)⁻¹ = (b : ENNReal)⁻¹ := by
  subst h
  have ha : a ≠ 0 := by rintro rfl; simp at hc
  push_cast
  rw [ENNReal.mul_inv (Or.inl (by exact_mod_cast ha)) (Or.inl (ENNReal.natCast_ne_top a)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast ha) (ENNReal.natCast_ne_top a), one_mul]

section Main

variable {r : ℕ} (hr : r ≤ n) (T : DecisionTree Λ n) (D : Array Λ n)

/-- The image map σ ↦ σ ∘ pad(τ_σ) of the coupling. -/
def gmap (σ : Equiv.Perm (Fin n)) : Fin r ↪ Fin n :=
  (pad hr (limT (run T (fun _ => restrictArray D σ.toEmbedding)))).trans σ.toEmbedding

variable {T}

theorem gmap_good (hT : TouchesAtMost T r) (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    (List.ofFn (gmap hr T D σ)).take
        (touched (run T (fun _ => restrictArray D σ.toEmbedding) t).history).length =
      (touched (run T (fun _ => restrictArray D σ.toEmbedding) t).history).map σ :=
  good_pad hr σ _ _ (limT_nodup _) (limT_length T _ r (hT _)) (prefix_limT T _ r (hT _) t)

theorem gmap_run (hΛ : Λ.Nonempty) (hT : TouchesAtMost T r) (σ : Equiv.Perm (Fin n)) (t : ℕ) :
    run T (lazyOracle hΛ D (gmap hr T D σ)) t =
      run T (fun _ => restrictArray D σ.toEmbedding) t :=
  run_eq_of_good hΛ D _ σ T _ (Or.inr rfl) (gmap_good hr D hT σ) t

theorem fiber_eq (hΛ : Λ.Nonempty) (hT : TouchesAtMost T r) (σ0 σ : Equiv.Perm (Fin n)) (f : Fin r ↪ Fin n)
    (h0 : gmap hr T D σ0 = f) :
    gmap hr T D σ = f ↔
      (pad hr (limT (run T (fun _ => restrictArray D σ0.toEmbedding)))).trans
        σ.toEmbedding = f := by
  have e0 : run T (fun _ => restrictArray D σ0.toEmbedding) = run T (lazyOracle hΛ D f) := by
    funext t; rw [← h0, gmap_run hr D hΛ hT]
  constructor
  · intro h
    have e1 : run T (fun _ => restrictArray D σ.toEmbedding) = run T (lazyOracle hΛ D f) := by
      funext t; rw [← h, gmap_run hr D hΛ hT]
    unfold gmap at h
    rwa [e1, ← e0] at h
  · intro h
    have hrun : ∀ t, run T (lazyOracle hΛ D f) t =
        run T (fun _ => restrictArray D σ.toEmbedding) t := by
      apply run_eq_of_good hΛ D f σ T _ (Or.inl rfl)
      intro t
      rw [← e0, ← h]
      exact good_pad hr σ _ _ (limT_nodup _) (limT_length T _ r (hT _))
        (prefix_limT T _ r (hT _) t)
    have e1 : run T (fun _ => restrictArray D σ.toEmbedding) = run T (lazyOracle hΛ D f) :=
      (funext hrun).symm
    unfold gmap
    rw [e1, ← e0]; exact h

theorem card_gfiber (hΛ : Λ.Nonempty) (hT : TouchesAtMost T r) (f : Fin r ↪ Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmap hr T D σ = f).card *
      Fintype.card (Fin r ↪ Fin n) = Fintype.card (Equiv.Perm (Fin n)) := by
  have hne : ∀ f' : Fin r ↪ Fin n, (∃ σ0, gmap hr T D σ0 = f') →
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmap hr T D σ = f').card *
        Fintype.card (Fin r ↪ Fin n) = Fintype.card (Equiv.Perm (Fin n)) := by
    rintro f' ⟨σ0, h0⟩
    rw [Finset.filter_congr (fun σ _ => fiber_eq hr D hΛ hT σ0 σ f' h0)]
    exact card_fiber_mul _ _
  by_cases hf : ∃ σ0, gmap hr T D σ0 = f
  · exact hne f hf
  · exfalso
    have hP : 0 < Fintype.card (Equiv.Perm (Fin n)) := Fintype.card_pos
    have h1 := hne (gmap hr T D 1) ⟨1, rfl⟩
    have hE : 0 < Fintype.card (Fin r ↪ Fin n) := Fintype.card_pos_iff.mpr ⟨gmap hr T D 1⟩
    have hle : ∀ f' : Fin r ↪ Fin n,
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmap hr T D σ = f').card ≤
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmap hr T D σ = gmap hr T D 1).card := by
      intro f'
      by_cases h' : ∃ σ0, gmap hr T D σ0 = f'
      · exact (Nat.eq_of_mul_eq_mul_right hE ((hne f' h').trans h1.symm)).le
      · have : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmap hr T D σ = f') = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro σ _ hσ; exact h' ⟨σ, hσ⟩
        rw [this, Finset.card_empty]; exact Nat.zero_le _
    have hsum := Finset.card_eq_sum_card_fiberwise
      (f := fun σ : Equiv.Perm (Fin n) => gmap hr T D σ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
    have hf0 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmap hr T D σ = f).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro σ _ hσ; exact hf ⟨σ, hσ⟩
    have hc : 0 < (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        gmap hr T D σ = gmap hr T D 1).card := by
      rcases Nat.eq_zero_or_pos (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        gmap hr T D σ = gmap hr T D 1).card with h | h
      · rw [h, zero_mul] at h1; omega
      · exact h
    have hlt := Finset.sum_lt_sum (s := (Finset.univ : Finset (Fin r ↪ Fin n))) (fun f' _ => hle f')
      ⟨f, Finset.mem_univ _, by rw [hf0]; exact hc⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hsum, Finset.card_univ] at hlt
    rw [mul_comm] at hlt
    omega

end Main

end L31

end L31sec

open L31 in
theorem solution (Λ : Set NNReal) (hΛ : Λ.Nonempty)
    (n r : ℕ) (_hn : 1 ≤ n) (hr : r ≤ n) (T : DecisionTree Λ n) (hT : TouchesAtMost T r)
    (D : Array Λ n) :
    uniformImage (permutationTrace D T) = uniformImage (lazyTrace hΛ (r := r) D T) ∧
      ImageCoupling hΛ (r := r) D T := by
  have htr : ∀ σ, permutationTrace D T σ = lazyTrace hΛ D T (gmap hr T D σ) := by
    intro σ; funext t
    simp only [permutationTrace, lazyTrace, trace, gmap_run hr D hΛ hT]
  have hcard : ∀ f : Fin r ↪ Fin n,
      ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => gmap hr T D σ = f).card : ENNReal) *
        (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹ =
        (Fintype.card (Fin r ↪ Fin n) : ENNReal)⁻¹ := fun f =>
    ennreal_frac _ _ _ (card_gfiber hr D hΛ hT f) Fintype.card_ne_zero
  constructor
  · unfold uniformImage
    simp_rw [htr]
    rw [← Finset.sum_fiberwise Finset.univ (gmap hr T D)]
    apply Finset.sum_congr rfl
    intro f _
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]),
      Finset.sum_const, ← Nat.cast_smul_eq_nsmul ENNReal, smul_smul, hcard f]
  · refine ⟨fun σ f => if gmap hr T D σ = f then (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)⁻¹
      else 0, ?_, ?_, ?_⟩
    · intro σ; simp
    · intro f
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, hcard f]
    · intro σ f hw
      have hg : gmap hr T D σ = f := by
        by_contra h; simp [h] at hw
      subst hg
      refine ⟨?_, htr σ⟩
      funext t
      simp only [permutationImages, lazyImages, gmap_run hr D hΛ hT]
      exact (gmap_good hr D hT σ t).symm
