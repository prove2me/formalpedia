-- Prove2me | solution 1 for ProperEqExtensive.PPADRed.circ_math
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:29:55.465877+00:00
-- url     : https://prove2.me/submissions/33e084c7-f23e-4b15-88c4-7d6ceefb7724

import Mathlib
import Definitions.hex_ff.hex_2d.Def_ProperEqExtensive_PPADRed_Circ
import Theorems.hex_bd.hex_7b.Thm_ProperEqExtensive_T57_lemma_4_1_exists
open Classical
namespace ProperEqExtensive
namespace L41a
variable (T : TFDP)
theorem l41a_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]
theorem l41a_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le
theorem l41a_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩
theorem l41a_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'
theorem l41a_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (l41a_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')
theorem l41a_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he
theorem l41a_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := l41a_anc_depth_le T h
  have := T.depth_lt b j ((l41a_mem_acts T).1 hb)
  omega
theorem l41a_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (l41a_not_anc_parent T ha)
  rcases l41a_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm
theorem l41a_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (l41a_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h
theorem l41a_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  l41a_anc_lt T (l41a_anc_root T τ) (Ne.symm h)
theorem l41a_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((l41a_mem_acts T).2 h)
theorem l41a_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_le_parent T hx hj).trans ih
theorem l41a_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := l41a_le_anc T hx (l41a_anc_root T τ)
  rwa [hx.1] at this
def face (σ : Fin T.m) : Set (Fin T.m → ℝ) := {x | x ∈ T.seqPoly ∧ x σ = 1}
theorem l41a_ustar_eq (u : Fin T.m → ℝ) (σ : Fin T.m) :
    T.ustar u σ = sSup ((fun x => ip u x) '' face T σ) := rfl
theorem l41a_ip_le (u : Fin T.m → ℝ) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x ≤ ∑ k, |u k| := by
  unfold ip
  apply Finset.sum_le_sum
  intro k _
  have h0 := hx.2.2 k
  have h1 := l41a_le_one T hx k
  calc u k * x k ≤ |u k * x k| := le_abs_self _
    _ = |u k| * x k := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |u k| * 1 := by gcongr
    _ = |u k| := mul_one _
theorem l41a_bdd (u : Fin T.m → ℝ) (σ : Fin T.m) :
    BddAbove ((fun x => ip u x) '' face T σ) := by
  refine ⟨∑ k, |u k|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact l41a_ip_le T u hx.1
noncomputable def l41a_x (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  match h : T.dec τ with
  | none => 1
  | some j => if τ = a j then l41a_x a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h
theorem l41a_x_none (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m}
    (h : T.dec τ = none) : l41a_x T a w τ = 1 := by
  rw [l41a_x]; split <;> simp_all
theorem l41a_x_some (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : l41a_x T a w τ =
      if τ = a j then l41a_x T a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ := by
  rw [l41a_x]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl
theorem l41a_x_root (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) : l41a_x T a w T.root = 1 :=
  l41a_x_none T a w ((T.dec_eq_none_iff _).2 rfl)
theorem l41a_x_flow (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (j : Fin T.k) : l41a_x T a w (T.parent j) = ∑ σ ∈ T.acts j, l41a_x T a w σ := by
  rw [← Finset.add_sum_erase _ _ (ha j)]
  rw [l41a_x_some T a w ((l41a_mem_acts T).1 (ha j)), if_pos rfl]
  have : ∀ b ∈ (T.acts j).erase (a j), l41a_x T a w b = w b := by
    intro b hb
    rw [l41a_x_some T a w ((l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb)),
      if_neg (Finset.ne_of_mem_erase hb)]
  rw [Finset.sum_congr rfl this]
  ring
theorem l41a_x_mem (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (hnn : ∀ τ, 0 ≤ l41a_x T a w τ) : l41a_x T a w ∈ T.seqPoly :=
  ⟨l41a_x_root T a w, l41a_x_flow T a ha w, hnn⟩
theorem l41a_pure_nonneg (c : Fin T.k → Fin T.m) (τ : Fin T.m) : 0 ≤ l41a_x T c 0 τ := by
  match h : T.dec τ with
  | none => rw [l41a_x_none T c 0 h]; norm_num
  | some j =>
    rw [l41a_x_some T c 0 h]
    split_ifs
    · simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      exact l41a_pure_nonneg c (T.parent j)
    · simp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h
noncomputable def l41a_choice (σ : Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ b ∈ T.acts j, T.Anc b σ then h.choose else (T.actions_nonempty j).choose
theorem l41a_choice_mem (σ : Fin T.m) (j : Fin T.k) : l41a_choice T σ j ∈ T.acts j := by
  unfold l41a_choice
  split_ifs with h
  · exact h.choose_spec.1
  · exact (l41a_mem_acts T).2 (T.actions_nonempty j).choose_spec
theorem l41a_pure_path (σ τ : Fin T.m) (hτ : T.Anc τ σ) : l41a_x T (l41a_choice T σ) 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    have hex : ∃ b ∈ T.acts j, T.Anc b σ := ⟨τ, hτa, hτ⟩
    have hc : τ = l41a_choice T σ j := by
      unfold l41a_choice
      rw [dif_pos hex]
      exact l41a_act_unique T hτa hex.choose_spec.1 hτ hex.choose_spec.2
    rw [if_pos hc]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact l41a_pure_path σ (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h
theorem l41a_face_nonempty (σ : Fin T.m) : (face T σ).Nonempty :=
  ⟨l41a_x T (l41a_choice T σ) 0,
    l41a_x_mem T _ (l41a_choice_mem T σ) 0 (l41a_pure_nonneg T _),
    l41a_pure_path T σ σ Relation.ReflTransGen.refl⟩
end L41a
end ProperEqExtensive
open Classical
namespace ProperEqExtensive
namespace ALG
open L41a
variable (T : TFDP)
noncomputable def alg_dl (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (τ : Fin T.m) : ℝ :=
  match T.dec τ with
  | none => 0
  | some j => W (b j) - W τ
theorem alg_dl_none (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m}
    (h : T.dec τ = none) : alg_dl T W b τ = 0 := by
  unfold alg_dl; rw [h]
theorem alg_dl_some (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : alg_dl T W b τ = W (b j) - W τ := by
  unfold alg_dl; rw [h]
theorem alg_sum_dec (g : Fin T.k → Fin T.m → ℝ) :
    ∑ a, (match T.dec a with | none => 0 | some j => g j a) = ∑ j, ∑ a ∈ T.acts j, g j a := by
  rw [← Finset.sum_fiberwise Finset.univ T.dec, Fintype.sum_option]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a => T.dec a = none),
      (match T.dec a with | none => 0 | some j => g j a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs : Finset.univ.filter (fun a => T.dec a = some j) = T.acts j := by
    ext a; simp [TFDP.acts]
  rw [hs]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [(l41a_mem_acts T).1 ha]
theorem alg_ip_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x = W T.root - ∑ τ, x τ * alg_dl T W b τ := by
  have hsplit : ip u x = ∑ a, W a * x a - ∑ j, W (b j) * x (T.parent j) := by
    unfold ip
    have e : ∀ τ, u τ * x τ = W τ * x τ -
        (∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j)) * x τ := by
      intro τ
      have := hbell τ
      rw [show u τ = W τ - ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j) by linarith]
      ring
    rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ T.parent (fun j => W (b j) * x (T.parent j))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.1 hj).2]
  have hflow : ∑ j, W (b j) * x (T.parent j) =
      ∑ a, (match T.dec a with | none => 0 | some j => W (b j) * x a) := by
    rw [alg_sum_dec T (fun j a => W (b j) * x a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx.2.1 j, Finset.mul_sum]
  rw [hsplit, hflow, ← Finset.sum_sub_distrib]
  have hpt : ∀ a, W a * x a - (match T.dec a with | none => 0 | some j => W (b j) * x a) =
      (if a = T.root then W T.root else 0) - x a * alg_dl T W b a := by
    intro a
    match h : T.dec a with
    | none =>
      have ha := (T.dec_eq_none_iff a).1 h
      subst ha
      rw [alg_dl_none T W b h, if_pos rfl, hx.1]; ring
    | some j =>
      have ha : a ≠ T.root := fun e => by rw [(T.dec_eq_none_iff a).2 e] at h; cases h
      rw [alg_dl_some T W b h, if_neg ha]; ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp
theorem alg_dl_nonneg (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j)) (τ : Fin T.m) : 0 ≤ alg_dl T W b τ := by
  match h : T.dec τ with
  | none => rw [alg_dl_none T W b h]
  | some j =>
    rw [alg_dl_some T W b h]
    have := hmax j τ ((l41a_mem_acts T).2 h)
    linarith
theorem alg_pure_path (σ : Fin T.m) (c : Fin T.k → Fin T.m)
    (hc : ∀ j a, a ∈ T.acts j → T.Anc a σ → c j = a) (τ : Fin T.m) (hτ : T.Anc τ σ) :
    l41a_x T c 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    rw [if_pos (hc j τ hτa hτ).symm]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact alg_pure_path σ c hc (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h
noncomputable def alg_c (σ : Fin T.m) (b : Fin T.k → Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ a ∈ T.acts j, T.Anc a σ then h.choose else b j
theorem alg_ustar_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j))
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    (σ : Fin T.m) :
    T.ustar u σ = W T.root - ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
  have hdl := alg_dl_nonneg T W b hmax
  apply le_antisymm
  · rw [l41a_ustar_eq]
    apply csSup_le ((l41a_face_nonempty T σ).image _)
    rintro _ ⟨x, hx, rfl⟩
    show ip u x ≤ _
    rw [alg_ip_eq T u W b hbell hx.1]
    have h1 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ := by
      refine Finset.sum_congr rfl (fun τ hτ => ?_)
      have hA := (Finset.mem_filter.1 hτ).2
      have : x τ = 1 := le_antisymm (l41a_le_one T hx.1 τ) (hx.2 ▸ l41a_le_anc T hx.1 hA)
      rw [this, one_mul]
    have h2 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ ≤
        ∑ τ, x τ * alg_dl T W b τ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ => mul_nonneg (hx.1.2.2 τ) (hdl τ))
    linarith
  · have hcs : ∀ j a, a ∈ T.acts j → T.Anc a σ → alg_c T σ b j = a := by
      intro j a ha hA
      have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
      unfold alg_c
      rw [dif_pos hex]
      exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA
    have hcm : ∀ j, alg_c T σ b j ∈ T.acts j := by
      intro j
      unfold alg_c
      split_ifs with h
      · exact h.choose_spec.1
      · exact hb j
    set z := l41a_x T (alg_c T σ b) 0 with hz
    have hzmem : z ∈ T.seqPoly := l41a_x_mem T _ hcm 0 (l41a_pure_nonneg T _)
    have hzσ : z σ = 1 := alg_pure_path T σ _ hcs σ Relation.ReflTransGen.refl
    have hle : ip u z ≤ T.ustar u σ := by
      rw [l41a_ustar_eq]
      exact le_csSup (l41a_bdd T u σ) ⟨z, ⟨hzmem, hzσ⟩, rfl⟩
    rw [alg_ip_eq T u W b hbell hzmem] at hle
    have hsum : ∑ τ, z τ * alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      split_ifs with hA
      · rw [hz, alg_pure_path T σ _ hcs τ hA, one_mul]
      · match h : T.dec τ with
        | none => rw [alg_dl_none T W b h, mul_zero]
        | some j =>
          rw [hz, l41a_x_some T _ 0 h]
          split_ifs with hτ
          · have : alg_dl T W b τ = 0 := by
              rw [alg_dl_some T W b h]
              have hc : alg_c T σ b j = b j := by
                unfold alg_c
                rw [dif_neg]
                rintro ⟨a, ha, hAa⟩
                have := hcs j a ha hAa
                exact hA (by rw [hτ, this]; exact hAa)
              rw [hτ, hc]; ring
            rw [this, mul_zero]
          · simp
    linarith
end ALG
end ProperEqExtensive
namespace ProperEqExtensive.PPADRed
open ProperEqExtensive
def gv (inp : ℕ → ℝ) (gs : List Gate) : List ℝ :=
  gs.foldl (fun vals g => vals ++ [g.eval inp vals]) []
def vv (inp : ℕ → ℝ) (gs : List Gate) (i : ℕ) : ℝ := (gv inp gs).getD i 0
def GoodG (N : ℕ) (gs : List Gate) (i : ℕ) (g : Gate) : Prop :=
  (∀ k, g = .input k → k < N) ∧ (∀ a ∈ g.args, a < i) ∧
    ∀ a b, g = .mul a b → (∃ q, gs[a]? = some (.const q)) ∨ (∃ q, gs[b]? = some (.const q))
def Good (N : ℕ) (gs : List Gate) : Prop := ∀ i (h : i < gs.length), GoodG N gs i gs[i]
def SpecP {β : Type} (N : ℕ) (gs0 : List Gate) (b : Bld β) (Q : β → List Gate → Prop) : Prop :=
  ∀ gs, gs0 <+: gs → Good N gs → gs <+: (b gs).2 ∧ Good N (b gs).2 ∧ Q (b gs).1 (b gs).2
def Slot (inp : ℕ → ℝ) (S : ℝ) (s : ℕ) (gs : List Gate) : Prop := s < gs.length ∧ vv inp gs s = S
def Stable {β : Type} (Q : β → List Gate → Prop) : Prop :=
  ∀ x gs gs', gs <+: gs' → Q x gs → Q x gs'
theorem k1_foldl_prefix (inp : ℕ → ℝ) (l : List Gate) (acc : List ℝ) :
    ∃ r, l.foldl (fun vals g => vals ++ [g.eval inp vals]) acc = acc ++ r := by
  induction l generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons g l ih =>
    obtain ⟨r, hr⟩ := ih (acc ++ [g.eval inp acc])
    exact ⟨[g.eval inp acc] ++ r, by simp [List.foldl_cons, hr]⟩
theorem k1_gv_len (inp : ℕ → ℝ) (gs : List Gate) : (gv inp gs).length = gs.length := by
  unfold gv
  suffices ∀ acc : List ℝ, (gs.foldl (fun vals g => vals ++ [g.eval inp vals]) acc).length =
      acc.length + gs.length by simpa using this []
  induction gs with
  | nil => simp
  | cons g l ih => intro acc; simp [List.foldl_cons, ih]; omega
theorem k1_gv_snoc (inp : ℕ → ℝ) (gs : List Gate) (g : Gate) :
    gv inp (gs ++ [g]) = gv inp gs ++ [g.eval inp (gv inp gs)] := by
  unfold gv; simp [List.foldl_append]
theorem k1_gv_prefix (inp : ℕ → ℝ) {gs gs' : List Gate} (h : gs <+: gs') :
    gv inp gs <+: gv inp gs' := by
  obtain ⟨l, rfl⟩ := h
  unfold gv
  rw [List.foldl_append]
  obtain ⟨r, hr⟩ := k1_foldl_prefix inp l (List.foldl (fun vals g => vals ++ [g.eval inp vals]) [] gs)
  rw [hr]; exact List.prefix_append _ _
theorem k1_vv_prefix (inp : ℕ → ℝ) {gs gs' : List Gate} (h : gs <+: gs') {i : ℕ}
    (hi : i < gs.length) : vv inp gs' i = vv inp gs i := by
  obtain ⟨r, hr⟩ := k1_gv_prefix inp h
  unfold vv
  rw [← hr]
  have : i < (gv inp gs).length := by rw [k1_gv_len]; exact hi
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ this]
  simp [List.getElem_append_left this]
theorem k1_slot_stable (inp : ℕ → ℝ) (S : ℝ) : Stable (fun s gs => Slot inp S s gs) := by
  intro s gs gs' h ⟨h1, h2⟩
  refine ⟨lt_of_lt_of_le h1 h.length_le, ?_⟩
  rw [k1_vv_prefix inp h h1, h2]
theorem k1_getElem?_prefix {gs gs' : List Gate} (h : gs <+: gs') {a : ℕ} (ha : a < gs.length) :
    gs'[a]? = gs[a]? := by
  obtain ⟨l, rfl⟩ := h
  rw [List.getElem?_append_left ha]
theorem k1_good_snoc {N : ℕ} {gs : List Gate} {g : Gate} (hg : Good N gs)
    (hG : GoodG N gs gs.length g) : Good N (gs ++ [g]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  have hpre : gs <+: gs ++ [g] := List.prefix_append _ _
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
  · rw [List.getElem_append_left hi]
    obtain ⟨h1, h2, h3⟩ := hg i hi
    refine ⟨h1, h2, fun a b hab => ?_⟩
    have hargs : a < i ∧ b < i := by
      have := h2; rw [hab] at this; simp [Gate.args] at this; exact this
    rcases h3 a b hab with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨q, by rw [k1_getElem?_prefix hpre (by omega)]; exact hq⟩
    · exact Or.inr ⟨q, by rw [k1_getElem?_prefix hpre (by omega)]; exact hq⟩
  · subst hi
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    obtain ⟨h1, h2, h3⟩ := hG
    refine ⟨h1, h2, fun a b hab => ?_⟩
    have hargs : a < gs.length ∧ b < gs.length := by
      have := h2; rw [hab] at this; simp [Gate.args] at this; exact this
    rcases h3 a b hab with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact Or.inl ⟨q, by rw [k1_getElem?_prefix hpre hargs.1]; exact hq⟩
    · exact Or.inr ⟨q, by rw [k1_getElem?_prefix hpre hargs.2]; exact hq⟩
theorem k1_emit_core (inp : ℕ → ℝ) {N : ℕ} {gs : List Gate} {g : Gate} (hg : Good N gs)
    (hG : GoodG N gs gs.length g) :
    gs <+: (emit g gs).2 ∧ Good N (emit g gs).2 ∧ (emit g gs).1 < (emit g gs).2.length ∧
      vv inp (emit g gs).2 (emit g gs).1 = g.eval inp (gv inp gs) := by
  refine ⟨List.prefix_append _ _, k1_good_snoc hg hG, by simp [emit], ?_⟩
  simp only [emit, vv, k1_gv_snoc]
  rw [List.getD_eq_getElem _ _ (by simp [k1_gv_len])]
  simp [List.getElem_append_right, k1_gv_len]
theorem k1_emit_const (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (q : ℚ) :
    SpecP N gs0 (emit (.const q)) (Slot inp (q : ℝ)) := by
  intro gs _ hg
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_core inp (g := .const q) hg
    ⟨by simp, by simp [Gate.args], by simp⟩
  exact ⟨h1, h2, h3, by rw [h4]; rfl⟩
theorem k1_emit_input (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (k : ℕ) (hk : k < N) :
    SpecP N gs0 (emit (.input k)) (Slot inp (inp k)) := by
  intro gs _ hg
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_core inp (g := .input k) hg
    ⟨by intro k' h; cases h; exact hk, by simp [Gate.args], by simp⟩
  exact ⟨h1, h2, h3, by rw [h4]; rfl⟩
theorem k1_vv_of_slot (inp : ℕ → ℝ) {gs0 gs : List Gate} (h : gs0 <+: gs) {S : ℝ} {a : ℕ}
    (ha : Slot inp S a gs0) : (gv inp gs).getD a 0 = S := (k1_slot_stable inp S a gs0 gs h ha).2
theorem k1_emit_bin (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (mk : ℕ → ℕ → Gate)
    (op : ℝ → ℝ → ℝ) (hmk : ∀ a b, (mk a b).args = [a, b]) (hin : ∀ a b k, mk a b ≠ .input k)
    (hmul : ∀ a b c d, mk a b ≠ .mul c d)
    (hev : ∀ a b (vals : List ℝ), (mk a b).eval inp vals = op (vals.getD a 0) (vals.getD b 0))
    {a b : ℕ} {va vb : ℝ} (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (mk a b)) (Slot inp (op va vb)) := by
  intro gs hpre hg
  have hl := hpre.length_le
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_core inp (g := mk a b) hg
    ⟨fun k h => absurd h (hin a b k), by have := ha.1; have := hb.1; rw [hmk]; simp; omega,
     fun c d h => absurd h (hmul a b c d)⟩
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, hev, k1_vv_of_slot inp hpre ha, k1_vv_of_slot inp hpre hb]
theorem k1_emit_add (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.add a b)) (Slot inp (va + vb)) :=
  k1_emit_bin inp N gs0 Gate.add (· + ·) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb
theorem k1_emit_sub (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.sub a b)) (Slot inp (va - vb)) :=
  k1_emit_bin inp N gs0 Gate.sub (· - ·) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb
theorem k1_emit_max (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.max a b)) (Slot inp (max va vb)) :=
  k1_emit_bin inp N gs0 Gate.max (fun x y => max x y) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb
theorem k1_emit_min (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) {a b : ℕ} {va vb : ℝ}
    (ha : Slot inp va a gs0) (hb : Slot inp vb b gs0) :
    SpecP N gs0 (emit (.min a b)) (Slot inp (min va vb)) :=
  k1_emit_bin inp N gs0 Gate.min (fun x y => min x y) (fun _ _ => rfl) (fun _ _ _ h => by cases h)
    (fun _ _ _ _ h => by cases h) (fun _ _ _ => rfl) ha hb
theorem k1_mulc (inp : ℕ → ℝ) (N : ℕ) (gs0 : List Gate) (q : ℚ) {a : ℕ} {va : ℝ}
    (ha : Slot inp va a gs0) : SpecP N gs0 (mulc q a) (Slot inp ((q : ℝ) * va)) := by
  intro gs hpre hg
  obtain ⟨h1, h2, h3, h4⟩ := k1_emit_const inp N gs0 q gs hpre hg
  set r := emit (.const q) gs with hr
  have hc : r.1 = gs.length := rfl
  have hpre2 : gs0 <+: r.2 := hpre.trans h1
  have hl := hpre2.length_le
  have hcq : r.2[r.1]? = some (.const q) := by simp [hr, emit]
  have hG : GoodG N r.2 r.2.length (.mul r.1 a) := by
    refine ⟨fun k h => (by cases h), ?_, fun c d h => ?_⟩
    · have := ha.1
      simp only [Gate.args, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> omega
    · cases h; exact Or.inl ⟨q, hcq⟩
  obtain ⟨g1, g2, g3, g4⟩ := k1_emit_core inp h2 hG
  refine ⟨h1.trans g1, g2, g3, ?_⟩
  show vv inp (emit (.mul r.1 a) r.2).2 (emit (.mul r.1 a) r.2).1 = _
  rw [g4]
  show (gv inp r.2).getD r.1 0 * (gv inp r.2).getD a 0 = _
  rw [show (gv inp r.2).getD r.1 0 = (q : ℝ) from h4, k1_vv_of_slot inp hpre2 ha]
theorem k1_lin {γ : Type} (inp : ℕ → ℝ) (N : ℕ) (g : γ → ℚ × ℕ) (w : γ → ℝ) (l : List γ) :
    ∀ (gs0 : List Gate) (base : ℕ) (vb : ℝ), Slot inp vb base gs0 →
      (∀ x ∈ l, Slot inp (w x) (g x).2 gs0) →
      SpecP N gs0 (lin base (l.map g)) (Slot inp (vb + (l.map (fun x => ((g x).1 : ℝ) * w x)).sum)) := by
  induction l with
  | nil =>
    intro gs0 base vb hb _ gs hpre hg
    refine ⟨List.prefix_refl _, hg, ?_⟩
    simpa [lin] using k1_slot_stable inp vb base gs0 gs hpre hb
  | cons x l ih =>
    intro gs0 base vb hb ht gs hpre hg
    have hb' := k1_slot_stable inp vb base gs0 gs hpre hb
    obtain ⟨h1, h2, h3⟩ := k1_mulc inp N gs ((g x).1)
      (k1_slot_stable inp _ _ gs0 gs hpre (ht x (by simp))) gs (List.prefix_refl _) hg
    set r1 := mulc (g x).1 (g x).2 gs
    obtain ⟨g1, g2, g3⟩ := k1_emit_add inp N r1.2 (k1_slot_stable inp vb base gs r1.2 h1 hb') h3
      r1.2 (List.prefix_refl _) h2
    set r2 := emit (.add base r1.1) r1.2
    have hpre2 : gs0 <+: r2.2 := (hpre.trans h1).trans g1
    obtain ⟨k1, k2, k3⟩ := ih r2.2 r2.1 _ g3
      (fun t' ht' => k1_slot_stable inp _ _ gs0 r2.2 hpre2 (ht t' (by simp [ht'])))
      r2.2 (List.prefix_refl _) g2
    refine ⟨(h1.trans g1).trans k1, k2, ?_⟩
    show Slot inp _ (lin r2.1 (l.map g) r2.2).1 (lin r2.1 (l.map g) r2.2).2
    have e : vb + ((x :: l).map (fun x => ((g x).1 : ℝ) * w x)).sum =
        vb + ((g x).1 : ℝ) * w x + (l.map (fun x => ((g x).1 : ℝ) * w x)).sum := by simp; ring
    rw [e]; exact k3
theorem k1_fmax {γ : Type} (inp : ℕ → ℝ) (N : ℕ) (g : γ → ℕ) (w : γ → ℝ) (l : List γ) :
    ∀ (gs0 : List Gate) (acc : ℕ) (va : ℝ), Slot inp va acc gs0 →
      (∀ x ∈ l, Slot inp (w x) (g x) gs0) →
      SpecP N gs0 (fmax acc (l.map g)) (Slot inp ((l.map w).foldl max va)) := by
  induction l with
  | nil =>
    intro gs0 acc va ha _ gs hpre hg
    refine ⟨List.prefix_refl _, hg, ?_⟩
    simpa [fmax] using k1_slot_stable inp va acc gs0 gs hpre ha
  | cons x l ih =>
    intro gs0 acc va ha hs gs hpre hg
    obtain ⟨h1, h2, h3⟩ := k1_emit_max inp N gs (k1_slot_stable inp va acc gs0 gs hpre ha)
      (k1_slot_stable inp _ _ gs0 gs hpre (hs x (by simp))) gs (List.prefix_refl _) hg
    set r := emit (.max acc (g x)) gs
    have hpre2 : gs0 <+: r.2 := hpre.trans h1
    obtain ⟨k1, k2, k3⟩ := ih r.2 r.1 _ h3
      (fun s' hs' => k1_slot_stable inp _ _ gs0 r.2 hpre2 (hs s' (by simp [hs'])))
      r.2 (List.prefix_refl _) h2
    exact ⟨h1.trans k1, k2, by simpa [fmax] using k3⟩
theorem k1_mapB {α β : Type} [DecidableEq α] [Inhabited β] (N : ℕ) (f : α → Bld β)
    (Q : α → β → List Gate → Prop) (hQ : ∀ a, Stable (Q a)) (l : List α) :
    ∀ gs0, (∀ a ∈ l, SpecP N gs0 (f a) (Q a)) →
      SpecP N gs0 (mapB f l) (fun F gs => ∀ a ∈ l, Q a (F a) gs) := by
  induction l with
  | nil => intro gs0 _ gs _ hg; exact ⟨List.prefix_refl _, hg, by simp⟩
  | cons a l ih =>
    intro gs0 hf gs hpre hg
    obtain ⟨h1, h2, h3⟩ := hf a (by simp) gs hpre hg
    set r1 := f a gs
    obtain ⟨k1, k2, k3⟩ := ih gs0 (fun b hb => hf b (by simp [hb])) r1.2 (hpre.trans h1) h2
    refine ⟨h1.trans k1, k2, ?_⟩
    intro b hb
    show Q b (if b = a then r1.1 else (mapB f l r1.2).1 b) (mapB f l r1.2).2
    by_cases hba : b = a
    · subst hba; rw [if_pos rfl]; exact hQ b _ _ _ k1 h3
    · rw [if_neg hba]
      exact k3 b (by simpa [hba] using hb)
theorem k1_mapB_stable {α β : Type} (Q : α → β → List Gate → Prop) (hQ : ∀ a, Stable (Q a))
    (l : List α) : Stable (fun (F : α → β) gs => ∀ a ∈ l, Q a (F a) gs) :=
  fun _ _ _ h hF a ha => hQ a _ _ _ h (hF a ha)
theorem k1_spec_mono {β : Type} {N : ℕ} {gs0 : List Gate} {b : Bld β} {Q Q' : β → List Gate → Prop}
    (h : SpecP N gs0 b Q) (hQ : ∀ x gs, Q x gs → Q' x gs) : SpecP N gs0 b Q' :=
  fun gs hpre hg => let ⟨a, b, c⟩ := h gs hpre hg; ⟨a, b, hQ _ _ c⟩
theorem k1_spec_pre {β : Type} {N : ℕ} {gs0 gs1 : List Gate} {b : Bld β} {Q : β → List Gate → Prop}
    (h : SpecP N gs0 b Q) (hp : gs0 <+: gs1) : SpecP N gs1 b Q :=
  fun gs hpre hg => h gs (hp.trans hpre) hg
end ProperEqExtensive.PPADRed
noncomputable section
open Classical
namespace ProperEqExtensive.PPADRed
open ProperEqExtensive ProperEqExtensive.L41a ProperEqExtensive.ALG
theorem k1_list_sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum = (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [h, ih]
theorem k1_list_sum_neg {α : Type} (l : List α) (f : α → ℝ) :
    (l.map (fun x => -f x)).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring
theorem k1_sum_finRange {n : ℕ} (f : Fin n → ℝ) : ((List.finRange n).map f).sum = ∑ x, f x := by
  rw [Fin.sum_univ_def]
theorem k1_sum_finRange_filter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (f : Fin n → ℝ) :
    (((List.finRange n).filter (fun x => decide (p x))).map f).sum =
      ∑ x ∈ Finset.univ.filter p, f x := by
  rw [k1_list_sum_filter, Finset.sum_filter, k1_sum_finRange]
  simp
theorem k1_foldl_max_ge (l : List ℝ) : ∀ x : ℝ, x ≤ l.foldl max x ∧ ∀ y ∈ l, y ≤ l.foldl max x := by
  induction l with
  | nil => intro x; simp
  | cons a l ih =>
    intro x
    obtain ⟨h1, h2⟩ := ih (max x a)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨(le_max_left x a).trans h1, ?_⟩
    rintro y (rfl | hy)
    · exact (le_max_right x y).trans h1
    · exact h2 y hy
theorem k1_foldl_max_mem (l : List ℝ) : ∀ x : ℝ, l.foldl max x = x ∨ l.foldl max x ∈ l := by
  induction l with
  | nil => intro x; simp
  | cons a l ih =>
    intro x
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max x a) with h | h
    · rw [h]
      rcases le_total x a with hxa | hxa
      · right; left; exact max_eq_right hxa
      · left; exact max_eq_left hxa
    · right; right; exact h
variable (T : TFDP)
theorem k1_actL_mem {j : Fin T.k} {a : Fin T.m} : a ∈ actL T j ↔ T.dec a = some j := by
  simp [actL]
theorem k1_act0_mem (j : Fin T.k) : T.dec (act0 T j) = some j := by
  obtain ⟨σ, hσ⟩ := T.actions_nonempty j
  have hσm : σ ∈ actL T j := (k1_actL_mem T).2 hσ
  unfold act0
  cases h : actL T j with
  | nil => rw [h] at hσm; simp at hσm
  | cons a l =>
    have : a ∈ actL T j := by rw [h]; simp
    simpa using (k1_actL_mem T).1 this
def Vof (W : Fin T.m → ℝ) (j : Fin T.k) : ℝ := ((actL T j).map W).foldl max (W (act0 T j))
theorem k1_Vof_ge (W : Fin T.m → ℝ) (j : Fin T.k) (a : Fin T.m) (ha : T.dec a = some j) :
    W a ≤ Vof T W j :=
  (k1_foldl_max_ge _ _).2 (W a) (List.mem_map_of_mem ((k1_actL_mem T).2 ha))
theorem k1_Vof_attained (W : Fin T.m → ℝ) (j : Fin T.k) :
    ∃ b, T.dec b = some j ∧ Vof T W j = W b := by
  rcases k1_foldl_max_mem ((actL T j).map W) (W (act0 T j)) with h | h
  · exact ⟨act0 T j, k1_act0_mem T j, h⟩
  · obtain ⟨b, hb, hbe⟩ := List.mem_map.1 h
    exact ⟨b, (k1_actL_mem T).1 hb, hbe.symm⟩
theorem k1_Vof_congr (W W' : Fin T.m → ℝ) (j : Fin T.k)
    (h : ∀ a, T.dec a = some j → W a = W' a) : Vof T W j = Vof T W' j := by
  unfold Vof
  rw [h _ (k1_act0_mem T j), List.map_congr_left (fun a ha => h a ((k1_actL_mem T).1 ha))]
def Wstep (u W : Fin T.m → ℝ) : Fin T.m → ℝ := fun τ => u τ + ((kidL T τ).map (Vof T W)).sum
def Wt (u : Fin T.m → ℝ) : ℕ → Fin T.m → ℝ
  | 0 => u
  | t + 1 => Wstep T u (Wt u t)
theorem k1_D_step (u : Fin T.m → ℝ) (t : ℕ) (σ : Fin T.m)
    (h : Wt T u (t + 2) σ ≠ Wt T u (t + 1) σ) :
    ∃ a j, T.dec a = some j ∧ T.parent j = σ ∧ Wt T u (t + 1) a ≠ Wt T u t a := by
  by_contra hc
  push Not at hc
  apply h
  show Wstep T u (Wt T u (t + 1)) σ = Wstep T u (Wt T u t) σ
  unfold Wstep
  congr 2
  apply List.map_congr_left
  intro j hj
  have hpj : T.parent j = σ := by simpa [kidL] using hj
  exact k1_Vof_congr T _ _ j (fun a ha => hc a j ha hpj)
theorem k1_D_card (u : Fin T.m → ℝ) : ∀ t σ, Wt T u (t + 1) σ ≠ Wt T u t σ →
    t + 1 ≤ (Finset.univ.filter (fun τ => T.depth σ ≤ T.depth τ)).card
  | 0, σ, _ => Finset.card_pos.2 ⟨σ, by simp⟩
  | t + 1, σ, h => by
    obtain ⟨a, j, ha, hpj, hD⟩ := k1_D_step T u t σ h
    have ih := k1_D_card u t a hD
    have hlt : T.depth σ < T.depth a := by rw [← hpj]; exact T.depth_lt a j ha
    have hsub : Finset.univ.filter (fun τ => T.depth a ≤ T.depth τ) ⊂
        Finset.univ.filter (fun τ => T.depth σ ≤ T.depth τ) := by
      rw [Finset.ssubset_iff_of_subset]
      · exact ⟨σ, by simp, by simp; omega⟩
      · intro τ; simp; omega
    have := Finset.card_lt_card hsub
    omega
theorem k1_stable (u : Fin T.m → ℝ) : Wt T u (T.m + 1) = Wt T u T.m := by
  funext σ
  by_contra h
  have h1 := k1_D_card T u T.m σ h
  have h2 : (Finset.univ.filter (fun τ => T.depth σ ≤ T.depth τ)).card ≤ T.m :=
    (Finset.card_filter_le _ _).trans (by simp)
  omega
def Wfin (u : Fin T.m → ℝ) : Fin T.m → ℝ := Wt T u T.m
def dlv (u : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  match T.dec τ with
  | none => 0
  | some j => Vof T (Wfin T u) j - Wfin T u τ
def ustDP (u : Fin T.m → ℝ) (σ : Fin T.m) : ℝ :=
  Wfin T u T.root + ((ancL T σ).map (fun τ => -dlv T u τ)).sum
theorem k1_ustDP (u : Fin T.m → ℝ) (σ : Fin T.m) : ustDP T u σ = T.ustar u σ := by
  set W := Wfin T u with hW
  choose b hb using fun j => k1_Vof_attained T W j
  have hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j) := by
    intro τ
    have hs : W τ = Wstep T u W τ := (congrFun (k1_stable T u) τ).symm
    rw [hs]
    unfold Wstep
    congr 1
    rw [kidL, k1_sum_finRange_filter]
    exact Finset.sum_congr rfl (fun j _ => (hb j).2)
  have hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j) := by
    intro j a ha
    rw [← (hb j).2]
    exact k1_Vof_ge T W j a ((l41a_mem_acts T).1 ha)
  rw [alg_ustar_eq T u W b (fun j => (l41a_mem_acts T).2 (hb j).1) hmax hbell σ]
  unfold ustDP
  rw [k1_list_sum_neg, ancL, k1_sum_finRange_filter, sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  unfold dlv alg_dl
  rcases h : T.dec τ with _ | j
  · rfl
  · show Vof T W j - W τ = W (b j) - W τ
    rw [(hb j).2]
end ProperEqExtensive.PPADRed
end
noncomputable section
open Classical
namespace ProperEqExtensive.PPADRed
open ProperEqExtensive ProperEqExtensive.L41a ProperEqExtensive.ALG
theorem k1_refStrat_mem (T : TFDP) : (fun τ => (refStrat T τ : ℝ)) ∈ T.seqPoly := by
  refine ⟨?_, ?_, ?_⟩
  · show ((refStrat T T.root : ℚ) : ℝ) = 1
    unfold refStrat
    rw [if_pos]; · simp
    intro τ' h j hj
    have := l41a_anc_root' T h
    subst this
    rw [(T.dec_eq_none_iff T.root).2 rfl] at hj
    cases hj
  · intro j
    have key : ∀ σ ∈ T.acts j, (refStrat T σ : ℝ) =
        if σ = act0 T j then (refStrat T (T.parent j) : ℝ) else 0 := by
      intro σ hσ
      have hd := (l41a_mem_acts T).1 hσ
      unfold refStrat
      by_cases hc : ∀ τ', T.Anc τ' (T.parent j) → ∀ j', T.dec τ' = some j' → τ' = act0 T j'
      · rw [if_pos hc]
        by_cases hs : σ = act0 T j
        · rw [if_pos hs, if_pos]
          intro τ' h j' hj'
          rcases (l41a_anc_child T hd).1 h with rfl | h
          · rw [hd] at hj'; cases hj'; exact hs
          · exact hc τ' h j' hj'
        · rw [if_neg hs, if_neg]
          · simp
          intro h
          exact hs (h σ Relation.ReflTransGen.refl j hd)
      · rw [if_neg hc, if_neg]
        · simp
        intro h
        exact hc (fun τ' h' j' hj' => h τ' ((l41a_anc_child T hd).2 (Or.inr h')) j' hj')
    rw [Finset.sum_congr rfl key, Finset.sum_ite_eq' (T.acts j) (act0 T j),
      if_pos ((l41a_mem_acts T).2 (k1_act0_mem T j))]
  · intro σ
    show (0 : ℝ) ≤ ((refStrat T σ : ℚ) : ℝ)
    unfold refStrat
    split_ifs <;> simp
namespace UT
variable (Γ : EFG)
def rP : Γ.Profile := fun l τ => (refStrat (Γ.T l) τ : ℝ)
def ut (i : Fin Γ.n) (x : Γ.Profile) (σ : Fin (Γ.T i).m) : ℝ :=
  (utConst Γ i σ : ℝ) + ((utTerms Γ i σ).map (fun p => (p.1 : ℝ) * x p.2.1 p.2.2)).sum
theorem k1_list_finset_swap {α ι : Type} (l : List α) (s : Finset ι) (f : ι → α → ℝ) :
    ∑ j ∈ s, (l.map (f j)).sum = (l.map (fun t => ∑ j ∈ s, f j t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]
theorem k1_list_flatMap_sum {α β : Type} (l : List α) (g : α → List β) (h : β → ℝ) :
    ((l.flatMap g).map h).sum = (l.map (fun t => ((g t).map h).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]
theorem k1_list_mul_sum {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum * c = (l.map (fun t => f t * c)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [add_mul, ih]
theorem k1_list_mul_sum' {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    c * (l.map f).sum = (l.map (fun t => c * f t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [mul_add, ih]
theorem k1_upd_ne (p : Γ.Profile) (j : Fin Γ.n) (v : Fin (Γ.T j).m → ℝ) {l : Fin Γ.n} (h : l ≠ j) :
    Function.update p j v l = p l := Function.update_of_ne h _ _
theorem k1_sum_map_add {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map f).sum + (l.map g).sum = (l.map (fun t => f t + g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [← ih]; ring
theorem k1_sum_map_sub {α : Type} (l : List α) (f g : α → ℝ) :
    (l.map f).sum - (l.map g).sum = (l.map (fun t => f t - g t)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [← ih]; ring
theorem k1_term (i : Fin Γ.n) (x : Γ.Profile) (t : EFGTerm Γ.n Γ.T) (j : Fin Γ.n) (hj : j ≠ i) :
    (t.pay i : ℝ) * ∏ l ∈ Finset.univ.erase i, Function.update (rP Γ) j (x j) l (t.seq l) =
      ((t.pay i * ∏ l ∈ (Finset.univ.erase i).erase j, refStrat (Γ.T l) (t.seq l) : ℚ) : ℝ) *
        x j (t.seq j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)]
  rw [Function.update_self]
  push_cast
  rw [Finset.prod_congr rfl (fun l hl => by
    rw [k1_upd_ne Γ (rP Γ) j (x j) (Finset.ne_of_mem_erase hl)])]
  simp only [rP]
  ring
theorem k1_ut_eq (i : Fin Γ.n) (x : Γ.Profile) (σ : Fin (Γ.T i).m) :
    ut Γ i x σ = ∑ j ∈ Finset.univ.erase i, Γ.uvec i (Function.update (rP Γ) j (x j)) σ -
      ((Γ.n : ℝ) - 2) * Γ.uvec i (rP Γ) σ := by
  unfold ut utConst utTerms EFG.uvec
  rw [k1_list_flatMap_sum, k1_list_finset_swap, k1_list_mul_sum', Rat.cast_list_sum, List.map_map,
    k1_sum_map_add, k1_sum_map_sub]
  congr 1
  apply List.map_congr_left
  intro t _
  rw [List.map_map, k1_sum_finRange_filter (fun j => j ≠ i), Finset.filter_ne']
  rw [Finset.sum_congr rfl (fun j hj => k1_term Γ i x t j (Finset.ne_of_mem_erase hj))]
  simp only [Function.comp, rP]
  push_cast
  ring
theorem k1_ip_uvec (i : Fin Γ.n) (q : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    ip (Γ.uvec i q) y = Γ.U i (Function.update q i y) := by
  unfold ip EFG.uvec EFG.U
  simp only [k1_list_mul_sum]
  rw [Finset.sum_congr rfl (fun σ _ => k1_list_sum_filter _ _ _), k1_list_finset_swap]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [decide_eq_true_eq]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_univ _)]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have hp : ∀ l ∈ Finset.univ.erase i, Function.update q i y l (t.seq l) = q l (t.seq l) :=
    fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Finset.prod_congr rfl hp]
  ring
def Bf (i : Fin Γ.n) (A : ∀ j, Fin (Γ.T i).m → Fin (Γ.T j).m → ℝ) (l : Fin Γ.n)
    (a : Fin (Γ.T i).m → ℝ) (c : Fin (Γ.T l).m → ℝ) : ℝ := ∑ σ, ∑ τ, A l σ τ * a σ * c τ
theorem k1_upd_mem (p : Γ.Profile) (hp : ∀ l, p l ∈ (Γ.T l).seqPoly) (j : Fin Γ.n)
    (v : Fin (Γ.T j).m → ℝ) (hv : v ∈ (Γ.T j).seqPoly) :
    ∀ l, Function.update p j v l ∈ (Γ.T l).seqPoly := by
  intro l
  by_cases h : l = j
  · subst h; rw [Function.update_self]; exact hv
  · rw [Function.update_of_ne h]; exact hp l
theorem k1_ut_ip (hΓ : Γ.IsPolymatrix) (i : Fin Γ.n) (x : Γ.Profile)
    (hx : ∀ j, x j ∈ (Γ.T j).seqPoly) (y : Fin (Γ.T i).m → ℝ) (hy : y ∈ (Γ.T i).seqPoly) :
    ip (ut Γ i x) y = ip (Γ.uvec i x) y := by
  have hr : ∀ l, rP Γ l ∈ (Γ.T l).seqPoly := fun l => k1_refStrat_mem (Γ.T l)
  obtain ⟨A, hA⟩ := hΓ i
  set E := Finset.univ.erase i with hE
  have hU : ∀ p : Γ.Profile, (∀ l, p l ∈ (Γ.T l).seqPoly) →
      Γ.U i p = ∑ l ∈ E, Bf Γ i A l (p i) (p l) := by
    intro p hp
    rw [hA p hp]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    unfold Bf; rfl
  have h1 : ip (ut Γ i x) y = ∑ j ∈ E, ip (Γ.uvec i (Function.update (rP Γ) j (x j))) y -
      ((Γ.n : ℝ) - 2) * ip (Γ.uvec i (rP Γ)) y := by
    unfold ip
    simp only [k1_ut_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [h1, k1_ip_uvec, k1_ip_uvec]
  simp only [k1_ip_uvec]
  rw [hU _ (k1_upd_mem Γ x hx i y hy), hU _ (k1_upd_mem Γ _ hr i y hy)]
  have hj : ∀ j ∈ E, Γ.U i (Function.update (Function.update (rP Γ) j (x j)) i y) =
      ∑ l ∈ E, Bf Γ i A l y (rP Γ l) + (Bf Γ i A j y (x j) - Bf Γ i A j y (rP Γ j)) := by
    intro j hjE
    have hji : j ≠ i := Finset.ne_of_mem_erase hjE
    rw [hU _ (k1_upd_mem Γ _ (k1_upd_mem Γ _ hr j (x j) (hx j)) i y hy), Function.update_self]
    have e : ∀ l ∈ E, Bf Γ i A l y (Function.update (Function.update (rP Γ) j (x j)) i y l) =
        Bf Γ i A l y (rP Γ l) + if l = j then Bf Γ i A j y (x j) - Bf Γ i A j y (rP Γ j) else 0 := by
      intro l hl
      have hli : l ≠ i := Finset.ne_of_mem_erase hl
      rw [Function.update_of_ne hli]
      by_cases hlj : l = j
      · subst hlj; rw [Function.update_self, if_pos rfl]; ring
      · rw [Function.update_of_ne hlj, if_neg hlj]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_ite_eq' E j, if_pos hjE]
  rw [Finset.sum_congr rfl hj, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_sub_distrib]
  have hc : (E.card : ℝ) = (Γ.n : ℝ) - 1 := by
    rw [hE, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have : 1 ≤ Γ.n := Nat.one_le_iff_ne_zero.2 (fun h => by have := i.2; omega)
    push_cast [Nat.cast_sub this]; ring
  have e2 : ∀ l ∈ E, Bf Γ i A l y (Function.update x i y l) = Bf Γ i A l y (x l) :=
    fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  have e3 : ∀ l ∈ E, Bf Γ i A l y (Function.update (rP Γ) i y l) = Bf Γ i A l y (rP Γ l) :=
    fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [Function.update_self, Function.update_self, Finset.sum_congr rfl e2, Finset.sum_congr rfl e3,
    nsmul_eq_mul, hc]
  ring
end UT
end ProperEqExtensive.PPADRed
end
namespace ProperEqExtensive.PPADRed
theorem k1_clf_swap {ρ : Type} {m : ℕ} (rows : List ρ) (F : ρ → Fin m → ℝ) :
    ∑ k, (rows.map (fun r => F r k)).sum = (rows.map (fun r => ∑ k, F r k)).sum := by
  induction rows with
  | nil => simp
  | cons a l ih => simp [Finset.sum_add_distrib, ih]
theorem k1_clf_mulsum {α : Type} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map f).sum * c = (l.map (fun t => f t * c)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [add_mul, ih]
theorem k1_clf {m : ℕ} {ρ : Type} (rows : List ρ) (A : ρ → Fin m → ℝ) (b h : ρ → ℝ)
    (x : Fin m → ℝ)
    (hfeas : ∃ y : Fin m → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ 1) ∧
      ∀ r ∈ rows, 0 < h r → ∑ l, A r l * y l ≤ b r)
    (hx : ∀ k, x k = max (min (x k - (rows.map (fun r =>
      A r k * min (max (h r) 0) (max (∑ l, A r l * x l - b r) 0))).sum) 1) 0) :
    ∀ r ∈ rows, 0 < h r → ∑ l, A r l * x l ≤ b r := by
  obtain ⟨y, hy, hyr⟩ := hfeas
  set lam : ρ → ℝ := fun r => min (max (h r) 0) (max (∑ l, A r l * x l - b r) 0) with hlam
  set G : Fin m → ℝ := fun k => (rows.map (fun r => A r k * lam r)).sum with hG
  have hcoord : ∀ k, G k * (x k - y k) ≤ 0 := by
    intro k
    have hk := hx k
    change x k = max (min (x k - G k) 1) 0 at hk
    obtain ⟨hy0, hy1⟩ := hy k
    rcases lt_trichotomy (G k) 0 with hg | hg | hg
    · have : x k = 1 := by
        rcases le_total (x k - G k) 1 with h1 | h1
        · rw [min_eq_left h1] at hk
          rcases le_total (x k - G k) 0 with h2 | h2
          · rw [max_eq_right h2] at hk; linarith
          · rw [max_eq_left h2] at hk; linarith
        · rw [min_eq_right h1, max_eq_left zero_le_one] at hk; exact hk
      rw [this]; nlinarith
    · rw [hg]; simp
    · have : x k = 0 := by
        rcases le_total (x k - G k) 1 with h1 | h1
        · rw [min_eq_left h1] at hk
          rcases le_total (x k - G k) 0 with h2 | h2
          · rw [max_eq_right h2] at hk; exact hk
          · rw [max_eq_left h2] at hk; linarith
        · rw [min_eq_right h1, max_eq_left zero_le_one] at hk; linarith
      rw [this]; nlinarith
  have hsum : ∑ k, G k * (x k - y k) ≤ 0 := Finset.sum_nonpos (fun k _ => hcoord k)
  have hswap : ∑ k, G k * (x k - y k) =
      (rows.map (fun r => lam r * (∑ l, A r l * x l - ∑ l, A r l * y l))).sum := by
    have e : ∀ k, G k * (x k - y k) = (rows.map (fun r => A r k * lam r * (x k - y k))).sum := by
      intro k
      simp only [hG]
      exact k1_clf_mulsum _ _ _
    rw [Finset.sum_congr rfl (fun k _ => e k), k1_clf_swap]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    ring
  have hlam0 : ∀ r, 0 ≤ lam r := fun r => le_min (le_max_right _ _) (le_max_right _ _)
  have hterm : ∀ r ∈ rows, lam r * (∑ l, A r l * x l - b r) ≤
      lam r * (∑ l, A r l * x l - ∑ l, A r l * y l) := by
    intro r hr
    rcases (hlam0 r).lt_or_eq with hpos | hz
    · have hh : 0 < h r := by
        by_contra hc
        push Not at hc
        have : lam r = 0 := by
          simp only [hlam]
          rw [max_eq_right hc]
          exact min_eq_left (le_max_right _ _)
        linarith
      have := hyr r hr hh
      exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
    · rw [← hz]; simp
  have hterm0 : ∀ r, 0 ≤ lam r * (∑ l, A r l * x l - b r) := by
    intro r
    rcases le_total (∑ l, A r l * x l - b r) 0 with hn | hn
    · have : lam r = 0 := by
        simp only [hlam]; rw [max_eq_right hn]; exact min_eq_right (le_max_right _ _)
      rw [this]; simp
    · exact mul_nonneg (hlam0 r) hn
  intro r0 hr0 hh0
  by_contra hc
  push Not at hc
  have hl0 : 0 < lam r0 := lt_min (lt_max_of_lt_left hh0) (lt_max_of_lt_left (by linarith))
  have hpos : 0 < lam r0 * (∑ l, A r0 l * x l - b r0) := mul_pos hl0 (by linarith)
  have hle : lam r0 * (∑ l, A r0 l * x l - b r0) ≤
      (rows.map (fun r => lam r * (∑ l, A r l * x l - b r))).sum :=
    List.single_le_sum (fun a ha => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 ha; exact hterm0 r) _ (List.mem_map_of_mem hr0)
  have hle2 : (rows.map (fun r => lam r * (∑ l, A r l * x l - b r))).sum ≤
      (rows.map (fun r => lam r * (∑ l, A r l * x l - ∑ l, A r l * y l))).sum :=
    List.sum_le_sum (fun r hr => hterm r hr)
  linarith
end ProperEqExtensive.PPADRed
noncomputable section
open Classical
namespace ProperEqExtensive.PPADRed
open ProperEqExtensive
theorem k1_bind {β γ : Type} {N : ℕ} {gs0 : List Gate} {b1 : Bld β} {b2 : β → Bld γ}
    {Q1 : β → List Gate → Prop} {Q2 : γ → List Gate → Prop}
    (h1 : SpecP N gs0 b1 Q1) (h2 : ∀ v gs1, gs0 <+: gs1 → Q1 v gs1 → SpecP N gs1 (b2 v) Q2) :
    SpecP N gs0 (bnd b1 b2) Q2 := by
  intro gs hpre hg
  obtain ⟨a1, a2, a3⟩ := h1 gs hpre hg
  obtain ⟨c1, c2, c3⟩ := h2 _ _ (hpre.trans a1) a3 _ (List.prefix_refl _) a2
  exact ⟨a1.trans c1, c2, c3⟩
theorem k1_ret {β : Type} {N : ℕ} {gs0 : List Gate} (v : β) (Q : β → List Gate → Prop)
    (h : ∀ gs, gs0 <+: gs → Q v gs) : SpecP N gs0 (fun gs => (v, gs)) Q :=
  fun gs hpre hg => ⟨List.prefix_refl _, hg, h gs hpre⟩
variable (Γ : EFG) (inp : ℕ → ℝ) (N : ℕ)
theorem k1_stU (gs0 : List Gate) (X : ℕ → ℕ)
    (hX : ∀ j τ, Slot inp (Γ.unflat inp j τ) (X (xslot Γ j τ)) gs0) (i : Fin Γ.n) :
    SpecP N gs0 (stU Γ i X) (fun U gs => ∀ σ ∈ List.finRange (Γ.T i).m,
      Slot inp (UT.ut Γ i (Γ.unflat inp) σ) (U σ) gs) := by
  unfold stU
  apply k1_mapB N _ (fun σ U gs => Slot inp (UT.ut Γ i (Γ.unflat inp) σ) U gs)
    (fun σ => k1_slot_stable inp _)
  intro σ _
  refine k1_bind (k1_emit_const inp N gs0 (utConst Γ i σ)) (fun c gs1 hp hc => ?_)
  exact k1_lin inp N (fun p : ℚ × (Σ j : Fin Γ.n, Fin (Γ.T j).m) => (p.1, X (xslot Γ p.2.1 p.2.2)))
    (fun p => Γ.unflat inp p.2.1 p.2.2) (utTerms Γ i σ) gs1 c _ hc
    (fun p _ => k1_slot_stable inp _ _ gs0 gs1 hp (hX _ _))
theorem k1_stV (T : TFDP) (Wv : Fin T.m → ℝ) (gs0 : List Gate) (W : Fin T.m → ℕ)
    (hW : ∀ τ, Slot inp (Wv τ) (W τ) gs0) :
    SpecP N gs0 (stV T W) (fun V gs => ∀ j ∈ List.finRange T.k, Slot inp (Vof T Wv j) (V j) gs) := by
  unfold stV
  apply k1_mapB N _ (fun j V gs => Slot inp (Vof T Wv j) V gs) (fun j => k1_slot_stable inp _)
  intro j _
  exact k1_fmax inp N W Wv (actL T j) gs0 (W (act0 T j)) (Wv (act0 T j)) (hW _) (fun a _ => hW a)
theorem k1_rounds (T : TFDP) (u : Fin T.m → ℝ) (U : Fin T.m → ℕ) (t : ℕ) :
    ∀ (s : ℕ) (gs0 : List Gate) (W : Fin T.m → ℕ), (∀ τ, Slot inp (u τ) (U τ) gs0) →
      (∀ τ, Slot inp (Wt T u s τ) (W τ) gs0) →
      SpecP N gs0 (rounds T U t W) (fun W' gs => ∀ τ, Slot inp (Wt T u (s + t) τ) (W' τ) gs) := by
  induction t with
  | zero =>
    intro s gs0 W _ hW
    exact k1_ret W _ (fun gs hp τ => k1_slot_stable inp _ _ gs0 gs hp (hW τ))
  | succ t ih =>
    intro s gs0 W hU hW
    show SpecP N gs0 (fun gs => rounds T U t
      (mapB (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, (stV T W gs).1 j))))
        (List.finRange T.m) (stV T W gs).2).1
      (mapB (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, (stV T W gs).1 j))))
        (List.finRange T.m) (stV T W gs).2).2) _
    refine k1_bind (b1 := stV T W)
      (b2 := fun V => fun gs => rounds T U t
        (mapB (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, V j)))) (List.finRange T.m) gs).1
        (mapB (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, V j)))) (List.finRange T.m) gs).2)
      (k1_stV inp N T (Wt T u s) gs0 W hW) (fun V gs1 hp hV => ?_)
    refine k1_bind (b1 := mapB (fun τ => lin (U τ) ((kidL T τ).map (fun j => (1, V j))))
        (List.finRange T.m)) (b2 := rounds T U t)
      (Q1 := fun W' gs => ∀ τ ∈ List.finRange T.m, Slot inp (Wt T u (s + 1) τ) (W' τ) gs)
      ?_ (fun W' gs2 hp2 hW' => ?_)
    · apply k1_mapB N _ (fun τ W' gs => Slot inp (Wt T u (s + 1) τ) W' gs)
        (fun τ => k1_slot_stable inp _)
      intro τ _
      have := k1_lin inp N (fun j => ((1 : ℚ), V j)) (Vof T (Wt T u s)) (kidL T τ) gs1 (U τ) (u τ)
        (k1_slot_stable inp _ _ gs0 gs1 hp (hU τ)) (fun j _ => hV j (List.mem_finRange j))
      refine k1_spec_mono this (fun v gs h => ?_)
      convert h using 2
      show Wstep T u (Wt T u s) τ = _
      unfold Wstep
      simp
    · have := ih (s + 1) gs2 W' (fun τ => k1_slot_stable inp _ _ gs0 gs2 (hp.trans hp2) (hU τ))
        (fun τ => hW' τ (List.mem_finRange τ))
      refine k1_spec_mono this (fun v gs h τ => ?_)
      have e : s + 1 + t = s + (t + 1) := by omega
      rw [← e]; exact h τ
def dval (T : TFDP) (u : Fin T.m → ℝ) (τ : Fin T.m) : Option (Fin T.k) → ℝ
  | none => 0
  | some j => Vof T (Wfin T u) j - Wfin T u τ
theorem k1_stD (T : TFDP) (u : Fin T.m → ℝ) (gs0 : List Gate) (zs : ℕ) (V : Fin T.k → ℕ)
    (W : Fin T.m → ℕ) (hz : Slot inp 0 zs gs0) (hV : ∀ j, Slot inp (Vof T (Wfin T u) j) (V j) gs0)
    (hW : ∀ τ, Slot inp (Wfin T u τ) (W τ) gs0) :
    SpecP N gs0 (stD T zs V W) (fun D gs => ∀ τ ∈ List.finRange T.m, Slot inp (dlv T u τ) (D τ) gs) := by
  unfold stD
  apply k1_mapB N _ (fun τ D gs => Slot inp (dlv T u τ) D gs) (fun τ => k1_slot_stable inp _)
  intro τ _
  show SpecP N gs0 (dgate T zs V W τ (T.dec τ)) (Slot inp (dval T u τ (T.dec τ)))
  cases T.dec τ with
  | none => exact k1_ret zs _ (fun gs hp => k1_slot_stable inp _ _ gs0 gs hp hz)
  | some j => exact k1_emit_sub inp N gs0 (hV j) (hW τ)
theorem k1_stS (T : TFDP) (u : Fin T.m → ℝ) (gs0 : List Gate) (W D : Fin T.m → ℕ)
    (hW : ∀ τ, Slot inp (Wfin T u τ) (W τ) gs0) (hD : ∀ τ, Slot inp (dlv T u τ) (D τ) gs0) :
    SpecP N gs0 (stS T W D) (fun S gs => ∀ σ ∈ List.finRange T.m, Slot inp (ustDP T u σ) (S σ) gs) := by
  unfold stS
  apply k1_mapB N _ (fun σ S gs => Slot inp (ustDP T u σ) S gs) (fun σ => k1_slot_stable inp _)
  intro σ _
  have := k1_lin inp N (fun τ => ((-1 : ℚ), D τ)) (dlv T u) (ancL T σ) gs0 (W T.root) _ (hW _)
    (fun τ _ => hD τ)
  refine k1_spec_mono this (fun v gs h => ?_)
  convert h using 2
  unfold ustDP
  simp
def hval {m : ℕ} (Sv : Fin m → ℝ) : Option (Fin m × Fin m) → ℝ
  | none => 1
  | some p => Sv p.2 - Sv p.1
theorem k1_hgate {m : ℕ} (gs0 : List Gate) (os : ℕ) (S : Fin m → ℕ) (Sv : Fin m → ℝ)
    (ho : Slot inp 1 os gs0) (hS : ∀ σ, Slot inp (Sv σ) (S σ) gs0) (o : Option (Fin m × Fin m)) :
    SpecP N gs0 (hgate os S o) (Slot inp (hval Sv o)) := by
  cases o with
  | none => exact k1_ret os _ (fun gs hp => k1_slot_stable inp _ _ gs0 gs hp ho)
  | some p => exact k1_emit_sub inp N gs0 (hS p.2) (hS p.1)
def lamv (i : Fin Γ.n) (xi Sv : Fin (Γ.T i).m → ℝ) (ρ : ℕ) : ℝ :=
  min (max (hval Sv ((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).hs) 0)
    (max ((((-((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).b : ℚ) : ℝ) +
      ((List.finRange (Γ.T i).m).map (fun l =>
        ((((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).a l : ℚ) : ℝ) * xi l)).sum)) 0)
theorem k1_rowB (gs0 : List Gate) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (S : Fin (Γ.T i).m → ℕ)
    (Sv : Fin (Γ.T i).m → ℝ) (hz : Slot inp 0 zs gs0) (ho : Slot inp 1 os gs0)
    (hX : ∀ j τ, Slot inp (Γ.unflat inp j τ) (X (xslot Γ j τ)) gs0)
    (hS : ∀ σ, Slot inp (Sv σ) (S σ) gs0) (ρ : ℕ) :
    SpecP N gs0 (rowB Γ i zs os X S ρ) (Slot inp (lamv Γ i (Γ.unflat inp i) Sv ρ)) := by
  unfold rowB
  dsimp only
  refine k1_bind (k1_emit_const inp N gs0 _) (fun c gs1 hp1 hc => ?_)
  refine k1_bind (k1_lin inp N _ (fun l => Γ.unflat inp i l) (List.finRange (Γ.T i).m) gs1 c _ hc
    (fun l _ => k1_slot_stable inp _ _ gs0 gs1 hp1 (hX i l))) (fun g gs2 hp2 hg => ?_)
  refine k1_bind (k1_emit_max inp N gs2 hg (k1_slot_stable inp _ _ gs0 gs2 (hp1.trans hp2) hz))
    (fun gp gs3 hp3 hgp => ?_)
  have hp03 := (hp1.trans hp2).trans hp3
  refine k1_bind (k1_hgate inp N gs3 os S Sv (k1_slot_stable inp _ _ gs0 gs3 hp03 ho)
    (fun σ => k1_slot_stable inp _ _ gs0 gs3 hp03 (hS σ)) _) (fun h gs4 hp4 hh => ?_)
  refine k1_bind (k1_emit_max inp N gs4 hh (k1_slot_stable inp _ _ gs0 gs4 (hp03.trans hp4) hz))
    (fun hp gs5 hp5 hhp => ?_)
  exact k1_emit_min inp N gs5 hhp (k1_slot_stable inp _ _ gs3 gs5 (hp4.trans hp5) hgp)
theorem k1_stL (gs0 : List Gate) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (S : Fin (Γ.T i).m → ℕ)
    (Sv : Fin (Γ.T i).m → ℝ) (hz : Slot inp 0 zs gs0) (ho : Slot inp 1 os gs0)
    (hX : ∀ j τ, Slot inp (Γ.unflat inp j τ) (X (xslot Γ j τ)) gs0)
    (hS : ∀ σ, Slot inp (Sv σ) (S σ) gs0) :
    SpecP N gs0 (stL Γ i zs os X S) (fun L gs => ∀ ρ ∈ List.range (rowsOf (Γ.T i) (ppadEps Γ)).length,
      Slot inp (lamv Γ i (Γ.unflat inp i) Sv ρ) (L ρ) gs) := by
  unfold stL
  exact k1_mapB N _ (fun ρ L gs => Slot inp (lamv Γ i (Γ.unflat inp i) Sv ρ) L gs)
    (fun ρ => k1_slot_stable inp _) _ gs0 (fun ρ _ => k1_rowB Γ inp N gs0 i zs os X S Sv hz ho hX hS ρ)
def outv (i : Fin Γ.n) (xi Sv : Fin (Γ.T i).m → ℝ) (σ : Fin (Γ.T i).m) : ℝ :=
  max (min (xi σ - (0 + ((List.range (rowsOf (Γ.T i) (ppadEps Γ)).length).map (fun ρ =>
    ((((rowsOf (Γ.T i) (ppadEps Γ)).getD ρ default).a σ : ℚ) : ℝ) * lamv Γ i xi Sv ρ)).sum)) 1) 0
theorem k1_stO (gs0 : List Gate) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ) (L : ℕ → ℕ)
    (Sv : Fin (Γ.T i).m → ℝ) (hz : Slot inp 0 zs gs0) (ho : Slot inp 1 os gs0)
    (hX : ∀ j τ, Slot inp (Γ.unflat inp j τ) (X (xslot Γ j τ)) gs0)
    (hL : ∀ ρ ∈ List.range (rowsOf (Γ.T i) (ppadEps Γ)).length,
      Slot inp (lamv Γ i (Γ.unflat inp i) Sv ρ) (L ρ) gs0) :
    SpecP N gs0 (stO Γ i zs os X L) (fun O gs => ∀ σ ∈ List.finRange (Γ.T i).m,
      Slot inp (outv Γ i (Γ.unflat inp i) Sv σ) (O σ) gs) := by
  unfold stO
  apply k1_mapB N _ (fun σ O gs => Slot inp (outv Γ i (Γ.unflat inp i) Sv σ) O gs)
    (fun σ => k1_slot_stable inp _)
  intro σ _
  unfold outB
  dsimp only
  refine k1_bind (k1_lin inp N _ (lamv Γ i (Γ.unflat inp i) Sv) _ gs0 zs _ hz hL)
    (fun s gs1 hp1 hs => ?_)
  refine k1_bind (k1_emit_sub inp N gs1 (k1_slot_stable inp _ _ gs0 gs1 hp1 (hX i σ)) hs)
    (fun d gs2 hp2 hd => ?_)
  refine k1_bind (k1_emit_min inp N gs2 hd (k1_slot_stable inp _ _ gs0 gs2 (hp1.trans hp2) ho))
    (fun e gs3 hp3 he => ?_)
  exact k1_emit_max inp N gs3 he (k1_slot_stable inp _ _ gs0 gs3 ((hp1.trans hp2).trans hp3) hz)
theorem k1_player (gs0 : List Gate) (i : Fin Γ.n) (zs os : ℕ) (X : ℕ → ℕ)
    (hz : Slot inp 0 zs gs0) (ho : Slot inp 1 os gs0)
    (hX : ∀ j τ, Slot inp (Γ.unflat inp j τ) (X (xslot Γ j τ)) gs0) :
    SpecP N gs0 (player Γ i zs os X) (fun O gs => ∀ σ : Fin (Γ.T i).m,
      Slot inp (outv Γ i (Γ.unflat inp i) (ustDP (Γ.T i) (UT.ut Γ i (Γ.unflat inp))) σ) (O σ) gs) := by
  set u := UT.ut Γ i (Γ.unflat inp) with hu
  unfold player
  refine k1_bind (k1_stU Γ inp N gs0 X hX i) (fun U gs1 hp1 hU => ?_)
  have hU' : ∀ τ, Slot inp (u τ) (U τ) gs1 := fun τ => hU τ (List.mem_finRange τ)
  refine k1_bind (k1_rounds inp N (Γ.T i) u U (Γ.T i).m 0 gs1 U hU' hU') (fun W gs2 hp2 hW => ?_)
  have hW' : ∀ τ, Slot inp (Wfin (Γ.T i) u τ) (W τ) gs2 := fun τ => by
    have := hW τ; rw [zero_add] at this; exact this
  have hp02 := hp1.trans hp2
  refine k1_bind (k1_stV inp N (Γ.T i) (Wfin (Γ.T i) u) gs2 W hW') (fun V gs3 hp3 hV => ?_)
  have hp03 := hp02.trans hp3
  refine k1_bind (k1_stD inp N (Γ.T i) u gs3 zs V W (k1_slot_stable inp _ _ gs0 gs3 hp03 hz)
    (fun j => hV j (List.mem_finRange j)) (fun τ => k1_slot_stable inp _ _ gs2 gs3 hp3 (hW' τ)))
    (fun D gs4 hp4 hD => ?_)
  have hp04 := hp03.trans hp4
  refine k1_bind (k1_stS inp N (Γ.T i) u gs4 W D
    (fun τ => k1_slot_stable inp _ _ gs2 gs4 (hp3.trans hp4) (hW' τ))
    (fun τ => hD τ (List.mem_finRange τ))) (fun S gs5 hp5 hS => ?_)
  have hp05 := hp04.trans hp5
  refine k1_bind (k1_stL Γ inp N gs5 i zs os X S (ustDP (Γ.T i) u)
    (k1_slot_stable inp _ _ gs0 gs5 hp05 hz) (k1_slot_stable inp _ _ gs0 gs5 hp05 ho)
    (fun j τ => k1_slot_stable inp _ _ gs0 gs5 hp05 (hX j τ))
    (fun σ => hS σ (List.mem_finRange σ))) (fun L gs6 hp6 hL => ?_)
  have hp06 := hp05.trans hp6
  refine k1_bind (k1_stO Γ inp N gs6 i zs os X L (ustDP (Γ.T i) u)
    (k1_slot_stable inp _ _ gs0 gs6 hp06 hz) (k1_slot_stable inp _ _ gs0 gs6 hp06 ho)
    (fun j τ => k1_slot_stable inp _ _ gs0 gs6 hp06 (hX j τ)) hL) (fun O gs7 hp7 hO => ?_)
  refine k1_ret _ _ (fun gs hp σ => ?_)
  simp only [dif_pos σ.2, Fin.eta]
  exact k1_slot_stable inp _ _ gs7 gs hp (hO σ (List.mem_finRange σ))
theorem k1_off_add (j : Fin Γ.n) :
    Γ.off j + (Γ.T j).m = ∑ l ∈ insert j (Finset.univ.filter (· < j)), (Γ.T l).m := by
  rw [Finset.sum_insert (by simp), add_comm]; rfl
theorem k1_off_le_dim (j : Fin Γ.n) : Γ.off j + (Γ.T j).m ≤ Γ.dim := by
  rw [k1_off_add]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
theorem k1_off_mono {j l : Fin Γ.n} (h : j < l) : Γ.off j + (Γ.T j).m ≤ Γ.off l := by
  rw [k1_off_add]
  apply Finset.sum_le_sum_of_subset
  intro x
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro (rfl | hx)
  · exact h
  · exact lt_trans hx h
theorem k1_decodeP_some {p : ℕ} {i : Fin Γ.n} (h : decodeP Γ p = some i) :
    1 + Γ.off i ≤ p ∧ p < 1 + Γ.off i + (Γ.T i).m := by
  have := List.find?_some h
  simpa using this
theorem k1_decodeP_eq (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : decodeP Γ (1 + Γ.off i + σ) = some i := by
  rcases hf : decodeP Γ (1 + Γ.off i + σ) with _ | j
  · exfalso
    unfold decodeP at hf
    have := List.find?_eq_none.1 hf i (List.mem_finRange i)
    simp at this
  · have hj := k1_decodeP_some Γ hf
    congr 1
    rcases lt_trichotomy j i with h | h | h
    · have := k1_off_mono Γ h; have := σ.2; omega
    · exact h
    · have := k1_off_mono Γ h; have := σ.2; omega
def outAll (i : Fin Γ.n) (σ : Fin (Γ.T i).m) : ℝ :=
  outv Γ i (Γ.unflat inp i) (ustDP (Γ.T i) (UT.ut Γ i (Γ.unflat inp))) σ
theorem k1_genB : SpecP (1 + Γ.dim) [] (genB Γ) (fun r gs => Slot inp 0 r.1 gs ∧
    ∀ i (σ : Fin (Γ.T i).m), Slot inp (outAll Γ inp i σ) (r.2 i σ) gs) := by
  unfold genB
  refine k1_bind (k1_spec_mono (k1_emit_const inp (1 + Γ.dim) [] 0)
    (fun v gs h => by simpa using h)) (fun zs gs1 hp1 hz => ?_)
  refine k1_bind (k1_mapB (1 + Γ.dim) (fun p => emit (.input p)) (fun p X gs => Slot inp (inp p) X gs)
    (fun p => k1_slot_stable inp _) (List.range' 1 Γ.dim) gs1 (fun p hp => k1_emit_input inp _ gs1 p
      (by have := List.mem_range'_1.1 hp; omega))) (fun X gs2 hp2 hX => ?_)
  have hX' : ∀ j τ, Slot inp (Γ.unflat inp j τ) (X (xslot Γ j τ)) gs2 := by
    intro j τ
    have := hX (xslot Γ j τ) (by
      rw [List.mem_range'_1]; unfold xslot
      have := k1_off_le_dim Γ j; have := τ.2; omega)
    exact this
  refine k1_bind (k1_spec_mono (k1_emit_const inp (1 + Γ.dim) gs2 1)
    (fun v gs h => by simpa using h)) (fun os gs3 hp3 ho => ?_)
  refine k1_bind (k1_mapB (1 + Γ.dim) (fun i => player Γ i zs os X)
    (fun i O gs => ∀ σ : Fin (Γ.T i).m, Slot inp (outAll Γ inp i σ) (O σ) gs)
    (fun i => fun _ _ _ h hO σ => k1_slot_stable inp _ _ _ _ h (hO σ)) (List.finRange Γ.n) gs3
    (fun i _ => k1_player Γ inp (1 + Γ.dim) gs3 i zs os X
      (k1_slot_stable inp _ _ gs1 gs3 (hp2.trans hp3) hz) ho
      (fun j τ => k1_slot_stable inp _ _ gs2 gs3 hp3 (hX' j τ)))) (fun O gs4 hp4 hO => ?_)
  exact k1_ret _ _ (fun gs hp => ⟨k1_slot_stable inp _ _ gs1 gs ((hp2.trans hp3).trans (hp4.trans hp)) hz,
    fun i σ => k1_slot_stable inp _ _ gs4 gs hp (hO i (List.mem_finRange i) σ)⟩)
end ProperEqExtensive.PPADRed
end
noncomputable section
open Classical
namespace ProperEqExtensive.PPADRed
open ProperEqExtensive
variable (T : TFDP)
theorem k1_sum_eV (σ : Fin T.m) (y : Fin T.m → ℝ) : ∑ l, ((eV σ l : ℚ) : ℝ) * y l = y σ := by
  have : ∀ l, ((eV σ l : ℚ) : ℝ) * y l = if l = σ then y l else 0 := by
    intro l; unfold eV; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun l _ => this l), Finset.sum_ite_eq']
  simp
theorem k1_rows_iff (ε : ℚ) (hε : 0 ≤ ε) (Sv y : Fin T.m → ℝ) :
    (∀ r ∈ rowsOf T ε, 0 < hval Sv r.hs → ∑ l, ((r.a l : ℚ) : ℝ) * y l ≤ (r.b : ℝ)) ↔
      (y ∈ T.seqPoly ∧ (∀ σ, ((ε : ℝ) / 2) ^ T.m ≤ y σ) ∧
        ∀ σ σ', Sv σ < Sv σ' → y σ ≤ ε * y σ') := by
  have hroot1 : ∑ l, (((eV T.root l : ℚ)) : ℝ) * y l = y T.root := k1_sum_eV T _ _
  have hneg : ∀ σ, ∑ l, (((-eV σ l : ℚ)) : ℝ) * y l = -y σ := by
    intro σ; rw [← k1_sum_eV T σ y, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_); push_cast; ring
  have hflow : ∀ j, ∑ l, (((eV (T.parent j) l - (if T.dec l = some j then 1 else 0) : ℚ)) : ℝ) * y l =
      y (T.parent j) - ∑ σ ∈ T.acts j, y σ := by
    intro j
    rw [← k1_sum_eV T (T.parent j) y, TFDP.acts, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split_ifs <;> push_cast <;> ring
  have hflow' : ∀ j, ∑ l, (((-(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)) : ℚ)) : ℝ) * y l =
      -(y (T.parent j) - ∑ σ ∈ T.acts j, y σ) := by
    intro j
    rw [← hflow j, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_); push_cast; ring
  have hcond : ∀ σ σ', ∑ l, (((eV σ l - ε * eV σ' l : ℚ)) : ℝ) * y l = y σ - ε * y σ' := by
    intro σ σ'
    rw [← k1_sum_eV T σ y, ← k1_sum_eV T σ' y, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_); push_cast; ring
  have hfl0 : (0 : ℝ) ≤ ((ε : ℝ) / 2) ^ T.m := pow_nonneg (by positivity) _
  constructor
  · intro H
    have mem1 : (⟨eV T.root, 1, none⟩ : Row T.m) ∈ rowsOf T ε := by simp [rowsOf]
    have mem2 : (⟨fun l => -eV T.root l, -1, none⟩ : Row T.m) ∈ rowsOf T ε := by simp [rowsOf]
    have h1 := H _ mem1 (by simp [hval])
    have h2 := H _ mem2 (by simp [hval])
    simp only at h1 h2
    rw [hroot1] at h1; rw [hneg] at h2
    push_cast at h1 h2
    have hfloor : ∀ σ, ((ε : ℝ) / 2) ^ T.m ≤ y σ := by
      intro σ
      have mem : (⟨fun l => -eV σ l, -(ε / 2) ^ T.m, none⟩ : Row T.m) ∈ rowsOf T ε := by
        simp only [rowsOf, List.mem_append, List.mem_map, List.mem_finRange, true_and]
        left; right; exact ⟨σ, rfl⟩
      have := H _ mem (by simp [hval])
      simp only at this
      rw [hneg] at this; push_cast at this; linarith
    refine ⟨⟨by linarith, fun j => ?_, fun σ => hfl0.trans (hfloor σ)⟩, hfloor, fun σ σ' hs => ?_⟩
    · have m1 : (⟨fun l => eV (T.parent j) l - (if T.dec l = some j then 1 else 0), 0, none⟩ : Row T.m)
          ∈ rowsOf T ε := by
        simp only [rowsOf, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        left; left; right; exact ⟨j, by simp⟩
      have m2 : (⟨fun l => -(eV (T.parent j) l - (if T.dec l = some j then 1 else 0)), 0, none⟩ : Row T.m)
          ∈ rowsOf T ε := by
        simp only [rowsOf, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
        left; left; right; exact ⟨j, by simp⟩
      have g1 := H _ m1 (by simp [hval])
      have g2 := H _ m2 (by simp [hval])
      simp only at g1 g2
      rw [hflow] at g1; rw [hflow'] at g2
      push_cast at g1 g2
      linarith
    · have mem : (⟨fun l => eV σ l - ε * eV σ' l, 0, some (σ, σ')⟩ : Row T.m) ∈ rowsOf T ε := by
        simp only [rowsOf, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        right; exact ⟨σ, σ', rfl⟩
      have := H _ mem (by simp [hval]; linarith)
      simp only at this
      rw [hcond] at this; push_cast at this; linarith
  · rintro ⟨hy, hfloor, hc⟩ r hr hh
    simp only [rowsOf, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_map,
      List.mem_finRange, true_and, List.not_mem_nil, or_false] at hr
    rcases hr with (((rfl | rfl) | ⟨j, rfl | rfl⟩) | ⟨σ, rfl⟩) | ⟨σ, σ', rfl⟩
    · simp only; rw [hroot1, hy.1]; push_cast; rfl
    · simp only; rw [hneg, hy.1]; push_cast; rfl
    · simp only; rw [hflow, hy.2.1 j]; push_cast; simp
    · simp only; rw [hflow', hy.2.1 j]; push_cast; simp
    · simp only; rw [hneg]; push_cast; linarith [hfloor σ]
    · simp only [hval] at hh
      simp only; rw [hcond]; push_cast; linarith [hc σ σ' (by linarith)]
end ProperEqExtensive.PPADRed
end
noncomputable section
open Classical
namespace ProperEqExtensive.PPADRed
open ProperEqExtensive
variable (Γ : EFG)
theorem k1_eps_pos : 0 < ppadEps Γ := by unfold ppadEps; positivity
theorem k1_eps_le : ppadEps Γ ≤ 2 / 3 := by
  unfold ppadEps
  have h : (2 : ℚ) ≤ 2 ^ ((Γ.enc.length + 10) ^ 6) := by
    calc (2 : ℚ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ((Γ.enc.length + 10) ^ 6) := pow_le_pow_right₀ (by norm_num)
          (Nat.one_le_iff_ne_zero.2 (by positivity))
  rw [div_le_iff₀ (by positivity)]
  nlinarith
theorem k1_ustar_congr (T : TFDP) (u u' : Fin T.m → ℝ) (h : ∀ y ∈ T.seqPoly, ip u y = ip u' y)
    (σ : Fin T.m) : T.ustar u σ = T.ustar u' σ := by
  unfold TFDP.ustar
  congr 1
  exact Set.image_congr (fun y hy => h y hy.1)
theorem k1_genB_spec (inp : ℕ → ℝ) :
    Good (1 + Γ.dim) (genB Γ []).2 ∧ Slot inp 0 (genB Γ []).1.1 (genB Γ []).2 ∧
      ∀ i (σ : Fin (Γ.T i).m), Slot inp (outAll Γ inp i σ) ((genB Γ []).1.2 i σ) (genB Γ []).2 := by
  obtain ⟨_, h2, h3, h4⟩ := k1_genB Γ inp [] (List.prefix_refl _) (fun i h => by simp at h)
  exact ⟨h2, h3, h4⟩
theorem k1_outVal (inp : ℕ → ℝ) (p : ℕ) (hp : p < 1 + Γ.dim) :
    ((gen Γ).outs.getD p 0 < (gen Γ).gates.length) ∧
    (((∃ i, ∃ σ : Fin (Γ.T i).m, p = 1 + Γ.off i + σ ∧ (gen Γ).outVal inp p = outAll Γ inp i σ)) ∨
      (gen Γ).outVal inp p = 0) := by
  obtain ⟨_, hz, hO⟩ := k1_genB_spec Γ inp
  unfold Circuit.outVal
  rcases hd : decodeP Γ p with _ | i
  · have hout : (gen Γ).outs.getD p 0 = (genB Γ []).1.1 := by
      show ((List.range (1 + Γ.dim)).map _).getD p 0 = _
      rw [List.getD_eq_getElem _ _ (by simpa using hp)]
      simp only [List.getElem_map, List.getElem_range, hd]
    rw [hout]
    exact ⟨hz.1, Or.inr hz.2⟩
  · obtain ⟨h1, h2⟩ := k1_decodeP_some Γ hd
    have hσ : p - 1 - Γ.off i < (Γ.T i).m := by omega
    have hout : (gen Γ).outs.getD p 0 = (genB Γ []).1.2 i (p - 1 - Γ.off i) := by
      show ((List.range (1 + Γ.dim)).map _).getD p 0 = _
      rw [List.getD_eq_getElem _ _ (by simpa using hp)]
      simp only [List.getElem_map, List.getElem_range, hd]
    rw [hout]
    have := hO i ⟨p - 1 - Γ.off i, hσ⟩
    exact ⟨this.1, Or.inl ⟨i, ⟨p - 1 - Γ.off i, hσ⟩, by simp only; omega, this.2⟩⟩
theorem k1_outVal_eq (inp : ℕ → ℝ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    (gen Γ).outVal inp (1 + Γ.off i + σ) = outAll Γ inp i σ := by
  obtain ⟨_, _, hO⟩ := k1_genB_spec Γ inp
  unfold Circuit.outVal
  have hp : 1 + Γ.off i + σ < 1 + Γ.dim := by have := k1_off_le_dim Γ i; have := σ.2; omega
  have hout : (gen Γ).outs.getD (1 + Γ.off i + σ) 0 = (genB Γ []).1.2 i σ := by
    show ((List.range (1 + Γ.dim)).map _).getD _ 0 = _
    rw [List.getD_eq_getElem _ _ (by simpa using hp)]
    simp only [List.getElem_map, List.getElem_range]
    rw [k1_decodeP_eq Γ i σ]
    show (genB Γ []).1.2 i (1 + Γ.off i + σ - 1 - Γ.off i) = _
    rw [show 1 + Γ.off i + (σ : ℕ) - 1 - Γ.off i = (σ : ℕ) by omega]
  rw [hout]
  exact (hO i σ).2
theorem k1_outAll_mem (inp : ℕ → ℝ) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    outAll Γ inp i σ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold outAll outv
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
theorem k1_shape : (gen Γ).HasShape (1 + Γ.dim) (1 + Γ.dim) ∧ (gen Γ).IsPL := by
  obtain ⟨hg, _, _⟩ := k1_genB_spec Γ 0
  refine ⟨⟨⟨fun i h => ⟨(hg i h).1, (hg i h).2.1⟩, fun o ho => ?_⟩, rfl, by simp [gen]⟩,
    fun i h a b hab => (hg i h).2.2 a b hab⟩
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem ho
  have hp' : p < 1 + Γ.dim := by simpa [gen] using hp
  have := (k1_outVal Γ 0 p hp').1
  rwa [List.getD_eq_getElem _ _ hp] at this
theorem k1_mapsCube : (gen Γ).MapsCube (1 + Γ.dim) (1 + Γ.dim) := by
  intro x _ o
  rcases (k1_outVal Γ (Circuit.extend x) o o.2).2 with ⟨i, σ, _, h⟩ | h
  · show (gen Γ).outVal _ o ∈ _
    rw [h]; exact k1_outAll_mem Γ _ i σ
  · show (gen Γ).outVal _ o ∈ _
    rw [h]; exact ⟨le_refl _, zero_le_one⟩
theorem k1_player_fix (inp : ℕ → ℝ) (i : Fin Γ.n)
    (hfix : ∀ σ : Fin (Γ.T i).m, Γ.unflat inp i σ = outAll Γ inp i σ) :
    Γ.unflat inp i ∈ (Γ.T i).seqPoly ∧ (∀ σ, ((ppadEps Γ : ℝ) / 2) ^ (Γ.T i).m ≤ Γ.unflat inp i σ) ∧
      ∀ σ σ', ustDP (Γ.T i) (UT.ut Γ i (Γ.unflat inp)) σ < ustDP (Γ.T i) (UT.ut Γ i (Γ.unflat inp)) σ' →
        Γ.unflat inp i σ ≤ ppadEps Γ * Γ.unflat inp i σ' := by
  set T := Γ.T i
  set x := Γ.unflat inp
  set Sv := ustDP T (UT.ut Γ i x)
  set rows := rowsOf T (ppadEps Γ)
  have hε0 : (0 : ℝ) < ppadEps Γ := by exact_mod_cast k1_eps_pos Γ
  have hε1 : (ppadEps Γ : ℝ) ≤ 2 / 3 := by
    have := (Rat.cast_le (K := ℝ)).2 (k1_eps_le Γ)
    simpa using this
  rw [← k1_rows_iff T (ppadEps Γ) (k1_eps_pos Γ).le Sv (x i)]
  obtain ⟨y, hyBR, hyfl⟩ := T57.lemma_4_1_exists T (UT.ut Γ i x) (ppadEps Γ) hε0 hε1
  have hyrows := (k1_rows_iff T (ppadEps Γ) (k1_eps_pos Γ).le Sv y).2
    ⟨hyBR.1, hyfl, fun σ σ' h => hyBR.2.2 σ σ' (by
      simp only [Sv, k1_ustDP] at h; exact h)⟩
  have hgetD : ∀ ρ ∈ List.range rows.length, rows.getD ρ default ∈ rows := by
    intro ρ hρ
    rw [List.getD_eq_getElem _ _ (List.mem_range.1 hρ)]
    exact List.getElem_mem _
  have key := k1_clf (List.range rows.length) (fun ρ l => (((rows.getD ρ default).a l : ℚ) : ℝ))
    (fun ρ => ((rows.getD ρ default).b : ℝ)) (fun ρ => hval Sv (rows.getD ρ default).hs) (x i)
    ⟨y, fun k => ⟨hyBR.1.2.2 k, L41a.l41a_le_one T hyBR.1 k⟩,
      fun ρ hρ hh => hyrows _ (hgetD ρ hρ) hh⟩
    (fun k => (hfix k).trans (by
      unfold outAll outv lamv
      simp only [zero_add, Rat.cast_neg, k1_sum_finRange, neg_add_eq_sub]
      rfl))
  intro r hr hh
  obtain ⟨ρ, hρ, rfl⟩ := List.getElem_of_mem hr
  have := key ρ (List.mem_range.2 hρ)
  rw [List.getD_eq_getElem _ _ hρ] at this
  exact this hh
theorem k1_main (hΓ : Γ.IsPolymatrix) (z : Fin (1 + Γ.dim) → ℝ)
    (hfp : (gen Γ).toFun (1 + Γ.dim) z = z) :
    Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend z)) := by
  set inp := Circuit.extend z
  set x := Γ.unflat inp
  have hfix : ∀ i (σ : Fin (Γ.T i).m), x i σ = outAll Γ inp i σ := by
    intro i σ
    have hp : 1 + Γ.off i + σ < 1 + Γ.dim := by have := k1_off_le_dim Γ i; have := σ.2; omega
    have h := congrFun hfp ⟨1 + Γ.off i + σ, hp⟩
    rw [← k1_outVal_eq Γ inp i σ]
    show inp (1 + Γ.off i + σ) = _
    unfold Circuit.toFun at h
    rw [h]
    show inp (1 + Γ.off i + σ) = z ⟨1 + Γ.off i + σ, hp⟩
    simp [inp, Circuit.extend, hp]
  have hP := fun i => k1_player_fix Γ inp i (hfix i)
  have hx : ∀ j, x j ∈ (Γ.T j).seqPoly := fun j => (hP j).1
  intro i
  obtain ⟨h1, h2, h3⟩ := hP i
  refine ⟨h1, h2, fun σ σ' hs => h3 σ σ' ?_⟩
  have e : ∀ τ, ustDP (Γ.T i) (UT.ut Γ i x) τ = (Γ.T i).ustar (Γ.uvec i x) τ := by
    intro τ
    rw [k1_ustDP]
    exact k1_ustar_congr (Γ.T i) _ _ (fun y hy => UT.k1_ut_ip Γ hΓ i x hx y hy) τ
  rw [e, e]; exact hs
theorem k1_circ_math (hΓ : Γ.IsPolymatrix) :
    (gen Γ).HasShape (1 + Γ.dim) (1 + Γ.dim) ∧ (gen Γ).IsPL ∧
      (gen Γ).MapsCube (1 + Γ.dim) (1 + Γ.dim) ∧
      ∀ z : Fin (1 + Γ.dim) → ℝ, z ∈ cube (1 + Γ.dim) → (gen Γ).toFun (1 + Γ.dim) z = z →
        Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend z)) :=
  ⟨(k1_shape Γ).1, (k1_shape Γ).2, k1_mapsCube Γ, fun z _ hfp => k1_main Γ hΓ z hfp⟩
end ProperEqExtensive.PPADRed
end
open ProperEqExtensive ProperEqExtensive.PPADRed in
theorem solution (Γ : EFG) (hΓ : Γ.IsPolymatrix) :
    (gen Γ).HasShape (1 + Γ.dim) (1 + Γ.dim) ∧ (gen Γ).IsPL ∧
      (gen Γ).MapsCube (1 + Γ.dim) (1 + Γ.dim) ∧
      ∀ z : Fin (1 + Γ.dim) → ℝ, z ∈ cube (1 + Γ.dim) → (gen Γ).toFun (1 + Γ.dim) z = z →
        Γ.IsEpsSeqProperEqFloor (ppadEps Γ) (Γ.unflat (Circuit.extend z)) :=
  ProperEqExtensive.PPADRed.k1_circ_math Γ hΓ
