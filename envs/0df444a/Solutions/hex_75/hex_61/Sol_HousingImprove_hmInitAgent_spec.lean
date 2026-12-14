-- Prove2me | solution 1 for HousingImprove.hmInitAgent_spec
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T18:14:08.634779+00:00
-- url     : https://prove2.me/submissions/1766fb28-5fdc-4068-a537-f851660f9282

import Mathlib
import Definitions.hex_de.hex_83.Def_HousingImprove_IsPImprovement
import Definitions.hex_da.hex_b0.Def_HousingImprove_Step
import Definitions.hex_e2.hex_b3.Def_HousingImprove_hmImproveProg
import Theorems.hex_c4.hex_f8.Thm_HousingImprove_preprocess_spec

open HousingImprove

namespace HMInitAgentProof

/-! ### Part 1: `Prog` and `Array` primitives -/

lemma run_pure {α : Type} (a : α) (c : ℕ) : (pure a : Prog α).run c = (a, c) := rfl
lemma run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (c : ℕ) :
    (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
lemma run_tick (k c : ℕ) : (tick k).run c = ((), c + k) := rfl
lemma run_opn {α : Type} (k : ℕ) (a : α) (c : ℕ) : (opn k a).run c = (a, c + k) := rfl
lemma run_rd {α : Type} (A : Array α) (i : ℕ) (d : α) (c : ℕ) :
    (rd A i d).run c = (A.getD i d, c + 1) := rfl
lemma run_wr {α : Type} (A : Array α) (i : ℕ) (v : α) (c : ℕ) :
    (wr A i v).run c = (A.setIfInBounds i v, c + 1) := rfl
lemma run_push {α : Type} (A : Array α) (v : α) (c : ℕ) :
    (push A v).run c = (A.push v, c + 1) := rfl
lemma run_pop {α : Type} (A : Array α) (c : ℕ) :
    (pop A).run c = ((A.back?, A.pop), c + 1) := rfl
lemma run_pushAt {α : Type} (A : Array (Array α)) (i : ℕ) (v : α) (c : ℕ) :
    (pushAt A i v).run c = (A.modify i (·.push v), c + 1) := rfl

lemma forL_ind_aux {α β : Type} (l : List α) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    ∀ suf pre b c, pre ++ suf = l → P pre suf b c →
      P l [] ((forL suf b f).run c).1 ((forL suf b f).run c).2
  | [], pre, b, c, hpre, hP => by
    simp only [List.append_nil] at hpre; subst hpre; exact hP
  | a :: suf, pre, b, c, hpre, hP => by
    have h1 := hstep pre a suf b c hpre hP
    have hpre' : (pre ++ [a]) ++ suf = l := by simp [List.append_assoc, hpre]
    have hrun : (forL (a :: suf) b f).run c =
        (forL suf ((f b a).run (c + 1)).1 f).run ((f b a).run (c + 1)).2 := rfl
    rw [hrun]
    exact forL_ind_aux l f P hstep suf (pre ++ [a]) _ _ hpre' h1

lemma forL_ind {α β : Type} (l : List α) (b : β) (c : ℕ) (f : β → α → Prog β)
    (P : List α → List α → β → ℕ → Prop)
    (hinit : P [] l b c)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    P l [] ((forL l b f).run c).1 ((forL l b f).run c).2 :=
  forL_ind_aux l f P hstep l [] b c rfl hinit

lemma whileF_ind {α : Type} (P : ℕ → α → ℕ → Prop) (Q : α → ℕ → Prop)
    (body : α → Prog (Option α))
    (hstep : ∀ m s c, P m s c →
      match (body s).run (c + 1) with
      | (none, c') => Q s c'
      | (some s', c') => ∃ m' < m, P m' s' c') :
    ∀ fuel m s c, m < fuel → P m s c →
      Q ((whileF fuel s body).run c).1 ((whileF fuel s body).run c).2
  | 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | fuel + 1, m, s, c, hlt, hP => by
    rw [whileF, run_bind, run_tick, run_bind]
    have h := hstep m s c hP
    cases hb : (body s).run (c + 1) with
    | mk opt c' =>
      rw [hb] at h
      cases opt with
      | none => simp only [run_pure]; exact h
      | some s' =>
        obtain ⟨m', hm', hP'⟩ := h
        exact whileF_ind P Q body hstep fuel m' s' c' (by omega) hP'

lemma getD_setIfInBounds {α : Type} (A : Array α) (i j : ℕ) (v d : α) :
    (A.setIfInBounds i v).getD j d = if j = i ∧ i < A.size then v else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Ne.symm hji]
  · simp [Array.getD, hi, Array.setIfInBounds]

lemma getD_modify {α : Type} (A : Array α) (i j : ℕ) (f : α → α) (d : α) :
    (A.modify i f).getD j d = if j = i ∧ i < A.size then f (A.getD i d) else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]; exact Array.getElem_modify_self ..
    · by_cases hj : j < A.size
      · simp [Array.getD, hi, hj, hji]; exact Array.getElem_modify_of_ne (Ne.symm hji) ..
      · simp [Array.getD, hi, hj, hji]
  · by_cases hj : j < A.size
    · have hne : i ≠ j := fun h => hi (h ▸ hj)
      simp [Array.getD, hi, hj]; exact Array.getElem_modify_of_ne hne ..
    · simp [Array.getD, hi, hj]

lemma back?_none_iff {α : Type} (A : Array α) : A.back? = none ↔ A.toList = [] := by
  cases A with | mk l => simp [Array.back?, List.getLast?_eq_none_iff]

lemma back?_some_toList {α : Type} (A : Array α) (x : α) (h : A.back? = some x) :
    A.toList = A.pop.toList ++ [x] := by
  cases A with
  | mk l =>
    cases l using List.reverseRecOn with
    | nil => simp [Array.back?] at h
    | append_singleton l' y =>
      simp only [Array.back?, Array.pop, List.size_toArray, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, Array.getElem?_eq_getElem (by simp : l'.length < (l' ++ [y]).length),
        List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
        Option.some.injEq] at h
      subst h
      simp [Array.pop, List.dropLast_concat]

lemma sum_sdiff_insert {α : Type} [DecidableEq α] (A S : Finset α) (x : α)
    (hxA : x ∈ A) (hxS : x ∉ S) (f : α → ℕ) :
    (∑ v ∈ A \ insert x S, f v) + f x = ∑ v ∈ A \ S, f v := by
  have heq : A \ insert x S = (A \ S).erase x := by
    ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [heq]
  exact Finset.sum_erase_add (A \ S) f (Finset.mem_sdiff.mpr ⟨hxA, hxS⟩)

/-! ### Part 2: `ValidFlat` wrapper from `preprocess_spec` -/

structure ValidFlat {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (F : Flat) : Prop where
  off_size : F.off.size = n + 1
  gid_size : F.gid.size = F.M
  own_size : F.own.size = F.M
  upF_size : F.upF.size = F.M
  dnF_size : F.dnF.size = F.M
  off_zero : F.off.getD 0 0 = 0
  off_end : F.off.getD n 0 = F.M
  off_step : ∀ a : Fin n, F.off.getD (a.val + 1) 0 = F.off.getD a.val 0 + (I.verts a).length
  node_spec : ∀ (a : Fin n) (i : ℕ) (_ : i < (I.verts a).length),
    let v := F.off.getD a.val 0 + i
    v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = ((I.verts a)[i]).val
  upF_nodup : ∀ v < F.M, (F.upF.getD v #[]).toList.Nodup
  dnF_nodup : ∀ v < F.M, (F.dnF.getD v #[]).toList.Nodup
  upF_mem : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length) (w : ℕ),
    w ∈ (F.upF.getD (F.off.getD a.val 0 + i) #[]).toList ↔
      ∃ (j : ℕ) (hj : j < (I.verts a).length),
        w = F.off.getD a.val 0 + j ∧ (I.verts a)[j] ∈ I.up a (I.verts a)[i]
  dnF_mem : ∀ v < F.M, ∀ w,
    v ∈ (F.dnF.getD w #[]).toList ↔ w < F.M ∧ w ∈ (F.upF.getD v #[]).toList
  dnF_lt : ∀ w < F.M, ∀ v ∈ (F.dnF.getD w #[]).toList, v < F.M

lemma validFlat_of_preprocess {n : ℕ} {H : Market (Fin n)} {I : HassePres n} (hI : Represents I H) :
    ValidFlat H I ((preprocess I).run 0).1 := by
  have h := preprocess_spec n H I 0 hI
  exact
    { off_size := h.2.2.1, gid_size := h.2.2.2.1, own_size := h.2.2.2.2.1,
      upF_size := h.2.2.2.2.2.1, dnF_size := h.2.2.2.2.2.2.1,
      off_zero := h.2.2.2.2.2.2.2.1, off_end := h.2.2.2.2.2.2.2.2.1,
      off_step := h.2.2.2.2.2.2.2.2.2.1, node_spec := h.2.2.2.2.2.2.2.2.2.2.1,
      upF_nodup := h.2.2.2.2.2.2.2.2.2.2.2.1, dnF_nodup := h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      upF_mem := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dnF_mem := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      dnF_lt := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 }

lemma ValidFlat.node_decompose {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (v : ℕ) (hv : v < F.M) :
    ∃ (a : Fin n) (i : ℕ) (_ : i < (I.verts a).length), v = F.off.getD a.val 0 + i := by
  have hex : ∃ k ≤ n, v < F.off.getD k 0 := ⟨n, le_rfl, hF.off_end.symm ▸ hv⟩
  set k := Nat.find hex
  have hk_spec : k ≤ n ∧ v < F.off.getD k 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have h2 := hk_spec.2; rw [hk0, hF.off_zero] at h2; omega
  have hk_prev : F.off.getD (k - 1) 0 ≤ v := by
    by_contra hlt; exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by omega⟩
  let a : Fin n := ⟨k - 1, by omega⟩
  have hstep := hF.off_step a
  have hk_eq : a.val + 1 = k := by change k - 1 + 1 = k; omega
  rw [hk_eq] at hstep
  have hk_prev' : F.off.getD a.val 0 ≤ v := hk_prev
  exact ⟨a, v - F.off.getD a.val 0, by omega, by omega⟩

lemma ValidFlat.node_of_own {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {a : Fin n} {v : ℕ} (hv : v < F.M) (hown : F.own.getD v 0 = a.val) :
    ∃ (i : ℕ) (_ : i < (I.verts a).length), v = F.off.getD a.val 0 + i := by
  obtain ⟨a', i, hi, rfl⟩ := hF.node_decompose v hv
  have ha' : a' = a := Fin.ext ((hF.node_spec a' i hi).2.1.symm.trans hown)
  subst ha'; exact ⟨i, hi, rfl⟩

lemma ValidFlat.gid_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.gid.getD v 0 < n := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  rw [(hF.node_spec a i hi).2.2]; exact ((I.verts a)[i]).isLt

lemma ValidFlat.upF_lt_own {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) {w : ℕ} (hw : w ∈ (F.upF.getD v #[]).toList) :
    w < F.M ∧ F.own.getD w 0 = F.own.getD v 0 := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  obtain ⟨j, hj, rfl, _⟩ := (hF.upF_mem a i hi w).mp hw
  exact ⟨(hF.node_spec a j hj).1, (hF.node_spec a j hj).2.1.trans (hF.node_spec a i hi).2.1.symm⟩

lemma ValidFlat.dnF_lt_own {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) {u : ℕ} (hu : u ∈ (F.dnF.getD v #[]).toList) :
    u < F.M ∧ F.own.getD u 0 = F.own.getD v 0 := by
  have hu_lt : u < F.M := hF.dnF_lt v hv u hu
  have hv_up : v ∈ (F.upF.getD u #[]).toList := ((hF.dnF_mem u hu_lt v).mp hu).2
  exact ⟨hu_lt, (hF.upF_lt_own hu_lt hv_up).2.symm⟩

lemma ValidFlat.upF_len_eq {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (hI : Represents I H) (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length) :
    (F.upF.getD (F.off.getD a.val 0 + i) #[]).size = (I.up a (I.verts a)[i]).length := by
  rw [← Array.length_toList]
  set o := F.off.getD a.val 0
  have hv_lt : o + i < F.M := (hF.node_spec a i hi).1
  have hnd_F : (F.upF.getD (o + i) #[]).toList.Nodup := hF.upF_nodup _ hv_lt
  have hnd_I : (I.up a (I.verts a)[i]).Nodup := (hI a).2.2.2.2.1 _
  have hcard : (F.upF.getD (o + i) #[]).toList.toFinset.card = (I.up a (I.verts a)[i]).toFinset.card := by
    apply Finset.card_bij (fun w hw =>
      have hw' := List.mem_toFinset.mp hw
      have hw_lt : w < F.M := (hF.upF_lt_own hv_lt hw').1
      (⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩ : Fin n))
    · intro w hw
      obtain ⟨j, hj, rfl, hmem⟩ := (hF.upF_mem a i hi w).mp (List.mem_toFinset.mp hw)
      have hg : (⟨F.gid.getD (o + j) 0, hF.gid_lt (hF.node_spec a j hj).1⟩ : Fin n) = (I.verts a)[j] :=
        Fin.ext (hF.node_spec a j hj).2.2
      rw [List.mem_toFinset, hg]; exact hmem
    · intro w1 hw1 w2 hw2 heq
      obtain ⟨j1, hj1, rfl, _⟩ := (hF.upF_mem a i hi w1).mp (List.mem_toFinset.mp hw1)
      obtain ⟨j2, hj2, rfl, _⟩ := (hF.upF_mem a i hi w2).mp (List.mem_toFinset.mp hw2)
      have hg1 : F.gid.getD (o + j1) 0 = ((I.verts a)[j1]).val := (hF.node_spec a j1 hj1).2.2
      have hg2 : F.gid.getD (o + j2) 0 = ((I.verts a)[j2]).val := (hF.node_spec a j2 hj2).2.2
      have hveq : (I.verts a)[j1] = (I.verts a)[j2] := Fin.ext (by rw [← hg1, ← hg2]; exact congrArg Fin.val heq)
      have hj_eq : j1 = j2 := (List.Nodup.getElem_inj_iff (hI a).1).mp hveq
      rw [hj_eq]
    · intro c hc
      have hc_up : c ∈ I.up a (I.verts a)[i] := List.mem_toFinset.mp hc
      have hc_acc : H.Acceptable a c := by
        have ⟨hb_acc, hbc, _⟩ := ((hI a).2.2.1 _ c).mp hc_up
        exact fun hca => hb_acc ((H.isStrictOrder a).trans _ c a hbc hca)
      obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (((hI a).2.1 c).mpr hc_acc)
      refine ⟨o + j, List.mem_toFinset.mpr ((hF.upF_mem a i hi _).mpr ⟨j, hj, rfl, hcj ▸ hc_up⟩), ?_⟩
      exact Fin.ext ((hF.node_spec a j hj).2.2.trans (congrArg Fin.val hcj))
  rwa [List.toFinset_card_of_nodup hnd_F, List.toFinset_card_of_nodup hnd_I] at hcard

def agentNodes {n : ℕ} (F : Flat) (a : Fin n) : Finset (Fin F.M) :=
  Finset.univ.filter (fun v : Fin F.M => F.own.getD v.val 0 = a.val)

lemma agentNodes_card_and_sum {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (a : Fin n) :
    (agentNodes F a).card = (I.verts a).length ∧
    (∑ v ∈ agentNodes F a, (F.upF.getD v.val #[]).size) =
      ((I.verts a).map fun b => (I.up a b).length).sum := by
  let emb : Fin (I.verts a).length → Fin F.M := fun i =>
    ⟨F.off.getD a.val 0 + i.val, (hF.node_spec a i.val i.isLt).1⟩
  have hbij : Finset.univ.image emb = agentNodes F a := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, agentNodes, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩; exact (hF.node_spec a i.val i.isLt).2.1
    · intro hown
      obtain ⟨i, hi, hv_eq⟩ := hF.node_of_own v.isLt hown
      exact ⟨⟨i, hi⟩, Fin.ext hv_eq.symm⟩
  have hinj : Function.Injective emb := fun i j h => by
    have hv : F.off.getD a.val 0 + i.val = F.off.getD a.val 0 + j.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  constructor
  · rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · rw [← hbij, Finset.sum_image (fun x _ y _ h => hinj h)]
    have h1 : ∀ i : Fin (I.verts a).length,
        (F.upF.getD (emb i).val #[]).size = (I.up a (I.verts a)[i.val]).length :=
      fun i => hF.upF_len_eq hI a i.val i.isLt
    simp_rw [h1]
    have hsum : ∀ (l : List (Fin n)) (f : Fin n → ℕ),
        (∑ i : Fin l.length, f l[i.val]) = (l.map f).sum := by
      intro l f; induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
          List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.sum_cons, ih]
    exact hsum (I.verts a) (fun b => (I.up a b).length)

/-! ### Part 3: Order and Hasse-diagram properties of `IsPImprovement` -/

lemma imp_properties {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} (himp : IsPImprovement p H H') :
    H'.lt p = H.lt p ∧
    (∀ a b c, b ≠ p → c ≠ p → (H'.lt a b c ↔ H.lt a b c)) ∧
    (∀ a b, H.lt a b p → H'.lt a b p) ∧
    (∀ a b, H'.lt a p b → H.lt a p b) := by
  obtain ⟨qs, hqs⟩ := himp
  induction qs generalizing H with
  | nil => rw [ImprovesAlong] at hqs; subst hqs; exact ⟨rfl, fun _ _ _ _ _ => Iff.rfl, fun _ _ h => h, fun _ _ h => h⟩
  | cons q qs ih =>
    obtain ⟨H1, ⟨hqne, hother, hne, hup, hdn⟩, hrest⟩ := hqs
    obtain ⟨hp1, hne1, hup1, hdn1⟩ := ih hrest
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hp1, hother p hqne.symm]
    · intro a b c hb hc
      rw [hne1 a b c hb hc]
      by_cases haq : a = q
      · subst haq; exact hne b c hb hc
      · rw [hother a haq]
    · intro a b h
      apply hup1
      by_cases haq : a = q
      · subst haq; exact hup b h
      · rw [hother a haq]; exact h
    · intro a b h
      have h1 := hdn1 a b h
      by_cases haq : a = q
      · subst haq; exact hdn b h1
      · rw [hother a haq] at h1; exact h1

lemma imp_verts_sub {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n}
    (hI : Represents I H) (hI' : Represents I' H') (himp : IsPImprovement p H H') (a : Fin n) :
    ∀ b ∈ I'.verts a, b = p ∨ b ∈ I.verts a := by
  obtain ⟨hp, hne, _, _⟩ := imp_properties himp
  intro b hb
  by_cases hbp : b = p
  · exact Or.inl hbp
  · right
    rw [(hI a).2.1]
    have hb' : H'.Acceptable a b := ((hI' a).2.1 b).mp hb
    by_cases hap : a = p
    · subst hap; rwa [Market.Acceptable, ← hp]
    · intro hba; exact hb' ((hne a b a hbp hap).mpr hba)

lemma imp_verts_len_le {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n}
    (hI : Represents I H) (hI' : Represents I' H') (himp : IsPImprovement p H H') (a : Fin n) :
    (I'.verts a).length ≤ (I.verts a).length + 1 := by
  have hsub : (I'.verts a).toFinset ⊆ insert p (I.verts a).toFinset := by
    intro b hb
    simp only [Finset.mem_insert, List.mem_toFinset] at hb ⊢
    exact imp_verts_sub hI hI' himp a b hb
  have hc := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hI' a).1] at hc
  calc (I'.verts a).length ≤ (insert p (I.verts a).toFinset).card := hc
    _ ≤ (I.verts a).toFinset.card + 1 := Finset.card_insert_le ..
    _ = (I.verts a).length + 1 := by rw [List.toFinset_card_of_nodup (hI a).1]

lemma imp_up_p_sub {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n}
    (hI : Represents I H) (hI' : Represents I' H') (himp : IsPImprovement p H H') (a : Fin n) :
    ∀ c ∈ I'.up a p, c ≠ p ∧ c ∈ I.verts a := by
  intro c hc
  have ⟨hp_acc, hpc, _⟩ := ((hI' a).2.2.1 p c).mp hc
  have hne : c ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hpc)
  have hc_acc' : H'.Acceptable a c := fun hca => hp_acc ((H'.isStrictOrder a).trans p c a hpc hca)
  have hc_v' : c ∈ I'.verts a := ((hI' a).2.1 c).mpr hc_acc'
  exact ⟨hne, (imp_verts_sub hI hI' himp a c hc_v').resolve_left hne⟩

lemma imp_up_p_len_le {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n}
    (hI : Represents I H) (hI' : Represents I' H') (himp : IsPImprovement p H H') (a : Fin n) :
    (I'.up a p).length ≤ (I.verts a).length := by
  have hsub : (I'.up a p).toFinset ⊆ (I.verts a).toFinset := fun c hc =>
    List.mem_toFinset.mpr (imp_up_p_sub hI hI' himp a c (List.mem_toFinset.mp hc)).2
  have hc := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup ((hI' a).2.2.2.2.1 p), List.toFinset_card_of_nodup (hI a).1] at hc

lemma imp_down_p_sub {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n}
    (hI : Represents I H) (hI' : Represents I' H') (himp : IsPImprovement p H H') (a : Fin n) :
    ∀ c ∈ I'.down a p, c ≠ p ∧ c ∈ I.verts a := by
  intro c hc
  have hup : p ∈ I'.up a c := ((hI' a).2.2.2.1 c p).mp hc
  have ⟨hc_acc', hcp, _⟩ := ((hI' a).2.2.1 c p).mp hup
  have hne : c ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hcp)
  have hc_v' : c ∈ I'.verts a := ((hI' a).2.1 c).mpr hc_acc'
  exact ⟨hne, (imp_verts_sub hI hI' himp a c hc_v').resolve_left hne⟩

lemma imp_down_p_len_le {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n}
    (hI : Represents I H) (hI' : Represents I' H') (himp : IsPImprovement p H H') (a : Fin n) :
    (I'.down a p).length ≤ (I.verts a).length := by
  have hsub : (I'.down a p).toFinset ⊆ (I.verts a).toFinset := fun c hc =>
    List.mem_toFinset.mpr (imp_down_p_sub hI hI' himp a c (List.mem_toFinset.mp hc)).2
  have hc := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup ((hI' a).2.2.2.2.2 p), List.toFinset_card_of_nodup (hI a).1] at hc

lemma exists_cover_up {n : ℕ} {H : Market (Fin n)} {I : HassePres n}
    (hI : Represents I H) (a b u : Fin n) (hb : H.Acceptable a b) (hbu : H.lt a b u) :
    ∃ d ∈ I.up a b, d = u ∨ H.lt a d u := by
  have hwf : WellFounded (H.lt a) :=
    letI : IsStrictOrder (Fin n) (H.lt a) := H.isStrictOrder a
    Finite.wellFounded_of_trans_of_irrefl _
  revert hbu
  induction u using hwf.induction with
  | h u ih =>
    intro hbu
    by_cases hex : ∃ c, H.lt a b c ∧ H.lt a c u
    · obtain ⟨c, hbc, hcu⟩ := hex
      obtain ⟨d, hd, hdc⟩ := ih c hcu hbc
      refine ⟨d, hd, Or.inr ?_⟩
      rcases hdc with rfl | hdc
      · exact hcu
      · exact (H.isStrictOrder a).trans d c u hdc hcu
    · exact ⟨u, ((hI a).2.2.1 b u).mpr ⟨hb, hbu, hex⟩, Or.inl rfl⟩

lemma exists_cover_down {n : ℕ} {H : Market (Fin n)} {I : HassePres n}
    (hI : Represents I H) (a u p : Fin n) (hu : H.Acceptable a u) (hup : H.lt a u p) :
    ∃ c ∈ I.down a p, u = c ∨ H.lt a u c := by
  have hwf : WellFounded (fun x y : Fin n => H.lt a y x) := by
    haveI : IsStrictOrder (Fin n) (fun x y => H.lt a y x) :=
      { irrefl := fun x => (H.isStrictOrder a).irrefl x
        trans := fun x y z h1 h2 => (H.isStrictOrder a).trans z y x h2 h1 }
    exact Finite.wellFounded_of_trans_of_irrefl _
  revert hu hup
  induction u using hwf.induction with
  | h u ih =>
    intro hu hup
    by_cases hex : ∃ c, H.lt a u c ∧ H.lt a c p
    · obtain ⟨c, huc, hcp⟩ := hex
      have hc_acc : H.Acceptable a c := fun hca => hu ((H.isStrictOrder a).trans u c a huc hca)
      obtain ⟨d, hd, hcd⟩ := ih c huc hc_acc hcp
      refine ⟨d, hd, Or.inr ?_⟩
      rcases hcd with rfl | hcd
      · exact huc
      · exact (H.isStrictOrder a).trans u c d huc hcd
    · exact ⟨u, ((hI a).2.2.2.1 u p).mpr (((hI a).2.2.1 u p).mpr ⟨hu, hup, hex⟩), Or.inl rfl⟩

lemma reach_H_lt_own {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v w : ℕ} (hv : v < F.M)
    (hrt : Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) v w) :
    w < F.M ∧ F.own.getD w 0 = F.own.getD v 0 := by
  induction hrt with
  | refl => exact ⟨hv, rfl⟩
  | tail _ hstep ih =>
    have h1 := hF.upF_lt_own ih.1 hstep
    exact ⟨h1.1, h1.2.trans ih.2⟩

lemma reach_H_iff {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (a : Fin n)
    (v w : ℕ) (hv : v < F.M) (hw : w < F.M)
    (hov : F.own.getD v 0 = a.val) (how : F.own.getD w 0 = a.val) :
    Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) v w ↔
      v = w ∨ H.lt a ⟨F.gid.getD v 0, hF.gid_lt hv⟩ ⟨F.gid.getD w 0, hF.gid_lt hw⟩ := by
  constructor
  · intro hrt
    induction hrt with
    | refl => exact Or.inl rfl
    | @tail y z hvy hyz ih =>
      have ⟨hy_lt, hy_own'⟩ := reach_H_lt_own hF hv hvy
      have hy_own : F.own.getD y 0 = a.val := hy_own'.trans hov
      obtain ⟨iy, hiy, hy_eq⟩ := hF.node_of_own hy_lt hy_own
      obtain ⟨iz, hiz, hz_eq, hup⟩ := (hF.upF_mem a iy hiy z).mp (hy_eq ▸ hyz)
      have hyz_lt : H.lt a ⟨F.gid.getD y 0, hF.gid_lt hy_lt⟩ ⟨F.gid.getD z 0, hF.gid_lt hw⟩ := by
        have hgy : (⟨F.gid.getD y 0, hF.gid_lt hy_lt⟩ : Fin n) = (I.verts a)[iy] :=
          Fin.ext (by dsimp only; rw [hy_eq]; exact (hF.node_spec a iy hiy).2.2)
        have hgz : (⟨F.gid.getD z 0, hF.gid_lt hw⟩ : Fin n) = (I.verts a)[iz] :=
          Fin.ext (by dsimp only; rw [hz_eq]; exact (hF.node_spec a iz hiz).2.2)
        rw [hgy, hgz]; exact (((hI a).2.2.1 _ _).mp hup).2.1
      rcases ih hy_lt hy_own with rfl | hlt
      · exact Or.inr hyz_lt
      · exact Or.inr ((H.isStrictOrder a).trans _ _ _ hlt hyz_lt)
  · rintro (rfl | hlt)
    · exact Relation.ReflTransGen.refl
    · have hwf : WellFounded (fun x y : Fin n => H.lt a y x) := by
        haveI : IsStrictOrder (Fin n) (fun x y => H.lt a y x) :=
          { irrefl := fun x => (H.isStrictOrder a).irrefl x
            trans := fun x y z h1 h2 => (H.isStrictOrder a).trans z y x h2 h1 }
        exact Finite.wellFounded_of_trans_of_irrefl _
      let bv : Fin n := ⟨F.gid.getD v 0, hF.gid_lt hv⟩
      let bw : Fin n := ⟨F.gid.getD w 0, hF.gid_lt hw⟩
      suffices h : ∀ (b1 : Fin n),
          H.Acceptable a b1 → H.lt a b1 bw →
          ∀ (x : ℕ) (hx : x < F.M), F.own.getD x 0 = a.val → F.gid.getD x 0 = b1.val →
            Relation.ReflTransGen (fun p q => q ∈ (F.upF.getD p #[]).toList) x w by
        obtain ⟨iv, hiv, hv_eq⟩ := hF.node_of_own hv hov
        have hacc : H.Acceptable a bv := by
          have hgb : bv = (I.verts a)[iv] := Fin.ext (by change F.gid.getD v 0 = _; rw [hv_eq]; exact (hF.node_spec a iv hiv).2.2)
          rw [hgb]; exact ((hI a).2.1 _).mp (List.getElem_mem hiv)
        exact h bv hacc hlt v hv hov rfl
      intro b1
      induction b1 using hwf.induction with
      | h b1 ih =>
        intro hb1 h1w x hx hox hgx
        obtain ⟨d, hd_up, hdw⟩ := exists_cover_up hI a b1 bw hb1 h1w
        have h1d : H.lt a b1 d := (((hI a).2.2.1 b1 d).mp hd_up).2.1
        have hd_acc : H.Acceptable a d := fun hda => hb1 ((H.isStrictOrder a).trans b1 d a h1d hda)
        obtain ⟨ix, hix, hx_eq⟩ := hF.node_of_own hx hox
        obtain ⟨id_, hid_, hd_eq⟩ := List.getElem_of_mem (((hI a).2.1 d).mpr hd_acc)
        set z := F.off.getD a.val 0 + id_
        have ⟨hz_lt, hz_own, hz_gid⟩ := hF.node_spec a id_ hid_
        have hbx : (I.verts a)[ix] = b1 := Fin.ext ((hF.node_spec a ix hix).2.2.symm.trans (hx_eq ▸ hgx))
        have hxz : z ∈ (F.upF.getD x #[]).toList := by
          rw [hx_eq, hF.upF_mem a ix hix z]
          exact ⟨id_, hid_, rfl, by rw [hbx, hd_eq]; exact hd_up⟩
        rcases hdw with rfl | hdw
        · obtain ⟨iw, hiw, hw_eq⟩ := hF.node_of_own hw how
          have hbw : (I.verts a)[iw] = bw :=
            Fin.ext ((hF.node_spec a iw hiw).2.2.symm.trans (by rw [← hw_eq]))
          have hij : id_ = iw := (List.Nodup.getElem_inj_iff (hI a).1).mp (hd_eq.trans hbw.symm)
          have hzw : z = w := by rw [hw_eq, show z = F.off.getD a.val 0 + id_ from rfl, hij]
          rw [← hzw]; exact Relation.ReflTransGen.single hxz
        · exact Relation.ReflTransGen.head hxz (ih d h1d hd_acc hdw z hz_lt hz_own (hz_gid.trans (congrArg Fin.val hd_eq)))

lemma q_char {n : ℕ} {p a : Fin n} {H H' : Market (Fin n)} {I' : HassePres n} {X : Equiv.Perm (Fin n)}
    (hI' : Represents I' H') (hcore : H.IsCore X) (himp : IsPImprovement p H H')
    (hap : a ≠ p) (hxap : X a ≠ p) :
    H'.lt a (X a) p ↔ ∃ c ∈ I'.down a p, X a = c ∨ H.lt a (X a) c := by
  obtain ⟨_, hne, _, _⟩ := imp_properties himp
  have hxa_acc : H.Acceptable a (X a) := hcore.1 a
  have hxa_acc' : H'.Acceptable a (X a) := fun h => hxa_acc ((hne a (X a) a hxap hap).mp h)
  constructor
  · intro hlt
    obtain ⟨c, hc_dn, hxc⟩ := exists_cover_down hI' a (X a) p hxa_acc' hlt
    have hcp : H'.lt a c p := (((hI' a).2.2.1 c p).mp (((hI' a).2.2.2.1 c p).mp hc_dn)).2.1
    have hc_ne_p : c ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hcp)
    refine ⟨c, hc_dn, ?_⟩
    rcases hxc with rfl | hxc
    · exact Or.inl rfl
    · exact Or.inr ((hne a (X a) c hxap hc_ne_p).mp hxc)
  · rintro ⟨c, hc_dn, hxc⟩
    have hcp : H'.lt a c p := (((hI' a).2.2.1 c p).mp (((hI' a).2.2.2.1 c p).mp hc_dn)).2.1
    have hc_ne_p : c ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hcp)
    rcases hxc with rfl | hxc
    · exact hcp
    · exact (H'.isStrictOrder a).trans (X a) c p ((hne a (X a) c hxap hc_ne_p).mpr hxc) hcp

lemma region_char_useP {n : ℕ} {p a b : Fin n} {H H' : Market (Fin n)} {I' : HassePres n}
    {X : Equiv.Perm (Fin n)} (hI' : Represents I' H') (hcore : H.IsCore X)
    (himp : IsPImprovement p H H') (huse : a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) :
    H'.Acceptable a p ∧ (H'.lt a p b ↔ ∃ c ∈ I'.up a p, c = b ∨ H.lt a c b) := by
  obtain ⟨_, hne, hup, hdn⟩ := imp_properties himp
  have hp_acc' : H'.Acceptable a p := by
    rcases huse with ⟨hap, hlt⟩ | ⟨hxap, _⟩
    · intro hpa
      have hxa_ne : X a ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hlt)
      exact hcore.1 a ((hne a (X a) a hxa_ne hap).mp ((H'.isStrictOrder a).trans (X a) p a hlt hpa))
    · intro hpa; exact hcore.1 a (hxap ▸ hdn a a hpa)
  refine ⟨hp_acc', ?_⟩
  constructor
  · intro hpb
    have hbp : b ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hpb)
    obtain ⟨c, hc_up, hcb⟩ := exists_cover_up hI' a p b hp_acc' hpb
    have hpc : H'.lt a p c := (((hI' a).2.2.1 p c).mp hc_up).2.1
    have hcp : c ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hpc)
    refine ⟨c, hc_up, ?_⟩
    rcases hcb with rfl | hcb
    · exact Or.inl rfl
    · exact Or.inr ((hne a c b hcp hbp).mp hcb)
  · rintro ⟨c, hc_up, hcb⟩
    have hpc : H'.lt a p c := (((hI' a).2.2.1 p c).mp hc_up).2.1
    have hcp : c ≠ p := fun h => (H'.isStrictOrder a).irrefl p (h ▸ hpc)
    rcases hcb with rfl | hcb
    · exact hpc
    · have hbp : b ≠ p := fun h => (H'.isStrictOrder a).irrefl p
        ((H'.isStrictOrder a).trans p c p hpc (hup a c (h ▸ hcb)))
      exact (H'.isStrictOrder a).trans p c b hpc ((hne a c b hcp hbp).mpr hcb)

lemma region_char_not_useP {n : ℕ} {p a b : Fin n} {H H' : Market (Fin n)} {X : Equiv.Perm (Fin n)}
    (himp : IsPImprovement p H H') (hnot : ¬ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p))) :
    H'.lt a (X a) b ↔ H.lt a (X a) b := by
  obtain ⟨hp, hne, hup, _⟩ := imp_properties himp
  by_cases hap : a = p
  · subst hap; rw [hp]
  · have hxap : X a ≠ p := fun h => hnot (Or.inr ⟨h, hap⟩)
    have hnotQ : ¬ H'.lt a (X a) p := fun h => hnot (Or.inl ⟨hap, h⟩)
    constructor
    · intro h
      have hbp : b ≠ p := fun hb => hnotQ (hb ▸ h)
      exact (hne a (X a) b hxap hbp).mp h
    · intro h
      have hbp : b ≠ p := fun hb => hnotQ (hup a (X a) (hb ▸ h))
      exact (hne a (X a) b hxap hbp).mpr h

/-! ### Part 4: Phase-by-phase lemmas for `hmInitAgent` -/

private abbrev initPosMemBody {n : ℕ} (stamp : ℕ) (s : Array ℕ × Array ℕ × ℕ) (b : Fin n) :
    Prog (Array ℕ × Array ℕ × ℕ) := do
  let pos ← wr s.1 b.val s.2.2
  let mem ← wr s.2.1 b.val stamp
  opn 1 (pos, mem, s.2.2 + 1)

private lemma phase1_pos_mem {n : ℕ} {H : Market (Fin n)} {I : HassePres n} (hI : Represents I H)
    (a : Fin n) (c0 : ℕ) (pos mem : Array ℕ)
    (hpos_sz : pos.size = n) (hmem_sz : mem.size = n)
    (hmem_le : ∀ b < n, mem.getD b 0 ≤ a.val) :
    let stamp := a.val + 1
    let res := (forL (I.verts a) (pos, mem, 0) (initPosMemBody stamp)).run c0
    res.1.1.size = n ∧ res.1.2.1.size = n ∧
    res.2 = c0 + 4 * (I.verts a).length ∧
    (∀ b < n, res.1.2.1.getD b 0 ≤ stamp) ∧
    (∀ b : Fin n, res.1.2.1.getD b.val 0 = stamp ↔ b ∈ I.verts a) ∧
    (∀ (k : ℕ) (hk : k < (I.verts a).length),
      res.1.1.getD ((I.verts a)[k]).val 0 = k ∧
      res.1.2.1.getD ((I.verts a)[k]).val 0 = stamp) := by
  let stamp := a.val + 1
  have hL := forL_ind (I.verts a) (pos, mem, 0) c0 (initPosMemBody stamp)
    (fun pre _ s c =>
      s.1.size = n ∧ s.2.1.size = n ∧ s.2.2 = pre.length ∧
      c = c0 + 4 * pre.length ∧
      (∀ b < n, s.2.1.getD b 0 ≤ stamp) ∧
      (∀ b : Fin n, s.2.1.getD b.val 0 = stamp ↔ b ∈ pre) ∧
      (∀ (k : ℕ) (hk : k < pre.length),
        s.1.getD (pre[k]).val 0 = k ∧ s.2.1.getD (pre[k]).val 0 = stamp))
    (⟨hpos_sz, hmem_sz, rfl, by simp, fun b hb => Nat.le_succ_of_le (hmem_le b hb),
      fun b => by simp only [List.not_mem_nil, iff_false]; have := hmem_le b.val b.isLt; omega,
      fun _ hk => by simp at hk⟩)
    (fun pre b _ s c hpre ⟨hps, hms, hi, hc, hmle, hmiff, hfilled⟩ => by
      have hstep : (initPosMemBody stamp s b).run (c + 1) =
          ((s.1.setIfInBounds b.val pre.length, s.2.1.setIfInBounds b.val stamp, pre.length + 1), c + 4) := by
        simp only [initPosMemBody, run_bind, run_wr, run_opn, hi]
      rw [hstep]
      have hb_not_pre : b ∉ pre := by
        have hnd := (hI a).1; rw [← hpre] at hnd
        intro hm; exact (List.nodup_append.mp hnd).2.2 b hm b (List.mem_cons_self ..) rfl
      refine ⟨by simp [hps], by simp [hms], by simp, by simp; omega, ?_, ?_, ?_⟩
      · intro x hx; rw [getD_setIfInBounds]
        by_cases hxb : x = b.val
        · simp [hxb, hms, b.isLt]
        · simp only [hxb, false_and, ↓reduceIte]; exact hmle x hx
      · intro x; rw [getD_setIfInBounds]
        by_cases hxb : x.val = b.val
        · have hx_eq : x = b := Fin.ext hxb
          rw [hx_eq]; simp [hms, b.isLt]
        · have hx_ne : x ≠ b := fun h => hxb (congrArg Fin.val h)
          simp only [hxb, false_and, ↓reduceIte, hmiff x, List.mem_append, List.mem_singleton, hx_ne, or_false]
      · intro k hk
        simp only [List.length_append, List.length_singleton] at hk
        by_cases hkeq : k = pre.length
        · subst hkeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          rw [getD_setIfInBounds, getD_setIfInBounds]; simp [hps, hms, b.isLt]
        · have hklt : k < pre.length := by omega
          simp only [List.getElem_append_left hklt]
          have hne : (pre[k]).val ≠ b.val := fun h => hb_not_pre (Fin.ext h ▸ List.getElem_mem hklt)
          rw [getD_setIfInBounds, getD_setIfInBounds]
          simp only [hne, false_and, ↓reduceIte]; exact hfilled k hklt)
  obtain ⟨h1, h2, _, h3, h4, h5, h6⟩ := hL
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private abbrev hmNodeOf (o stamp : ℕ) (mem pos : Array ℕ) (c : ℕ) : Prog (Option ℕ) := do
  let m ← rd mem c 0
  if m = stamp then
    let j ← rd pos c 0
    opn 1 (some (o + j))
  else opn 1 none

private lemma phase2_foundP {n : ℕ} (l : List (Fin n)) (p : Fin n) (c0 : ℕ) :
    let res := (forL l false fun f b => opn 1 (f || decide (b = p))).run c0
    res.1 = decide (p ∈ l) ∧ res.2 = c0 + 2 * l.length := by
  have h := forL_ind l false c0 (fun f b => opn 1 (f || decide (b = p)))
    (fun pre _ f c => f = decide (p ∈ pre) ∧ c = c0 + 2 * pre.length)
    ⟨rfl, by simp⟩
    (fun pre b _ f c _ ⟨hf, hc⟩ => by
      simp only [run_opn, List.length_append, List.length_singleton, List.mem_append, List.mem_singleton]
      refine ⟨?_, by omega⟩
      rw [hf]
      by_cases hbp : b = p
      · subst hbp; simp
      · by_cases hpp : p ∈ pre <;> simp [hbp, hpp, Ne.symm hbp])
  exact h

private lemma phase2_viaP {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n} {F : Flat}
    (hI : Represents I H) (hI' : Represents I' H') (hF : ValidFlat H I F)
    (himp : IsPImprovement p H H') (a : Fin n) (pos mem : Array ℕ) (c0 : ℕ)
    (hmem_iff : ∀ b : Fin n, mem.getD b.val 0 = a.val + 1 ↔ b ∈ I.verts a)
    (hpos_spec : ∀ (k : ℕ) (hk : k < (I.verts a).length),
      pos.getD ((I.verts a)[k]).val 0 = k ∧ mem.getD ((I.verts a)[k]).val 0 = a.val + 1) :
    let o := F.off.getD a.val 0
    let stamp := a.val + 1
    let upP := if decide (p ∈ I'.verts a) then I'.up a p else []
    let body := fun (acc : Array ℕ) (c : Fin n) => do
      match ← hmNodeOf o stamp mem pos c.val with
      | some v => push acc v
      | none => opn 1 acc
    let res := (forL upP #[] body).run c0
    res.1.toList.Nodup ∧
    res.1.size ≤ (I.verts a).length ∧
    res.2 ≤ c0 + 5 * (I.verts a).length ∧
    (∀ v, v ∈ res.1.toList ↔
      ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
        ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p) := by
  let o := F.off.getD a.val 0
  let stamp := a.val + 1
  let upP := if decide (p ∈ I'.verts a) then I'.up a p else []
  have hupP_eq : upP = I'.up a p := by
    simp only [upP]; split_ifs with hp
    · rfl
    · symm; rw [List.eq_nil_iff_forall_not_mem]
      intro c hc
      exact hp (decide_eq_true (((hI' a).2.1 p).mpr (((hI' a).2.2.1 p c).mp hc).1))
  let body := fun (acc : Array ℕ) (c : Fin n) => do
    match ← hmNodeOf o stamp mem pos c.val with
    | some v => push acc v
    | none => opn 1 acc
  have hL := forL_ind upP #[] c0 body
    (fun pre _ acc c =>
      acc.toList.Nodup ∧ acc.size = pre.length ∧ c = c0 + 5 * pre.length ∧
      ∀ v, v ∈ acc.toList ↔
        ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
          ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ pre)
    ⟨by simp, rfl, by simp, fun _ => by simp⟩
    (fun pre b _ acc c hpre ⟨hnd, hsz, hc, hmem⟩ => by
      have hb_up : b ∈ I'.up a p := by rw [← hupP_eq, ← hpre]; simp
      have hb_in_I : b ∈ I.verts a := (imp_up_p_sub hI hI' himp a b hb_up).2
      obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hb_in_I
      have ⟨hpos_j, hmem_j⟩ := hpos_spec j hj
      rw [hbj] at hpos_j hmem_j
      have hstep : (body acc b).run (c + 1) = (acc.push (o + j), c + 5) := by
        have hc5 : c + 1 + 1 + 1 + 1 + 1 = c + 5 := by omega
        simp only [body, hmNodeOf, stamp, run_bind, run_rd, hmem_j, ↓reduceIte, hpos_j, run_opn, run_push, hc5]
      rw [hstep]
      have ⟨hoj_lt, hoj_own, hoj_gid⟩ := hF.node_spec a j hj
      rw [hbj] at hoj_gid
      have hb_not_pre : b ∉ pre := by
        have hnd' := (hI' a).2.2.2.2.1 p; rw [← hupP_eq, ← hpre] at hnd'
        intro hm; exact (List.nodup_append.mp hnd').2.2 b hm b (List.mem_cons_self ..) rfl
      have hnot_acc : o + j ∉ acc.toList := fun hm => by
        obtain ⟨_, _, hg, hbm⟩ := (hmem (o + j)).mp hm
        have heq : (⟨F.gid.getD (o + j) 0, hg⟩ : Fin n) = b := Fin.ext hoj_gid
        exact hb_not_pre (heq ▸ hbm)
      refine ⟨?_, by simp [hsz], by simp; omega, ?_⟩
      · rw [Array.toList_push, List.nodup_append]
        exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => by
          simp at hy; rw [hy] at hxy; rw [hxy] at hx; exact hnot_acc hx⟩
      · intro v
        rw [Array.toList_push, List.mem_append, List.mem_singleton, hmem v]
        constructor
        · rintro (⟨hv, ho, hg, hm⟩ | rfl)
          · exact ⟨hv, ho, hg, List.mem_append_left _ hm⟩
          · refine ⟨hoj_lt, hoj_own, by rw [hoj_gid]; exact b.isLt, ?_⟩
            have heq : (⟨F.gid.getD (o + j) 0, by rw [hoj_gid]; exact b.isLt⟩ : Fin n) = b := Fin.ext hoj_gid
            rw [heq]; simp
        · rintro ⟨hv, ho, hg, hm⟩
          rw [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | heq
          · exact Or.inl ⟨hv, ho, hg, hm⟩
          · right
            obtain ⟨jv, hjv, hv_eq⟩ := hF.node_of_own hv ho
            have hgjv : (I.verts a)[jv] = b :=
              Fin.ext ((hF.node_spec a jv hjv).2.2.symm.trans (hv_eq ▸ congrArg Fin.val heq))
            have hjeq : jv = j := (List.Nodup.getElem_inj_iff (hI a).1).mp (hgjv.trans hbj.symm)
            rw [hv_eq, hjeq])
  obtain ⟨h1, h2, h3, h4⟩ := hL
  dsimp only [upP, body, o, stamp] at h1 h2 h3 h4
  have hupP_eq' : (if decide (p ∈ I'.verts a) then I'.up a p else []) = I'.up a p := hupP_eq
  have hlen := imp_up_p_len_le hI hI' himp a
  have hlen_u : (if decide (p ∈ I'.verts a) then I'.up a p else []).length = (I'.up a p).length :=
    congrArg List.length hupP_eq'
  exact ⟨h1, by omega, by omega, fun v => by rw [h4 v, hupP_eq']⟩

private lemma phase3_mark_dnP {n : ℕ} {p : Fin n} {H H' : Market (Fin n)} {I I' : HassePres n}
    (hI : Represents I H) (hI' : Represents I' H') (himp : IsPImprovement p H H')
    (a : Fin n) (mark : Array ℕ) (c0 : ℕ)
    (hmark_sz : mark.size = n) (hmark_le : ∀ b < n, mark.getD b 0 ≤ a.val) :
    let stamp := a.val + 1
    let dnP := if decide (p ∈ I'.verts a) then I'.down a p else []
    let res := (forL dnP mark fun mark c => wr mark c.val stamp).run c0
    res.1.size = n ∧
    res.2 ≤ c0 + 2 * (I.verts a).length ∧
    (∀ b < n, res.1.getD b 0 ≤ stamp) ∧
    (∀ b : Fin n, res.1.getD b.val 0 = stamp ↔ b ∈ I'.down a p) := by
  let stamp := a.val + 1
  let dnP := if decide (p ∈ I'.verts a) then I'.down a p else []
  have hdnP_eq : dnP = I'.down a p := by
    simp only [dnP]; split_ifs with hp
    · rfl
    · symm; rw [List.eq_nil_iff_forall_not_mem]
      intro c hc
      have ⟨hc_acc, hcp, _⟩ := ((hI' a).2.2.1 c p).mp (((hI' a).2.2.2.1 c p).mp hc)
      exact hp (decide_eq_true (((hI' a).2.1 p).mpr fun hpa => hc_acc ((H'.isStrictOrder a).trans c p a hcp hpa)))
  have hL := forL_ind dnP mark c0 (fun mark c => wr mark c.val stamp)
    (fun pre _ m c =>
      m.size = n ∧ c = c0 + 2 * pre.length ∧
      (∀ b < n, m.getD b 0 ≤ stamp) ∧
      (∀ b : Fin n, m.getD b.val 0 = stamp ↔ b ∈ pre))
    ⟨hmark_sz, by simp, fun b hb => Nat.le_succ_of_le (hmark_le b hb),
      fun b => by simp only [List.not_mem_nil, iff_false]; have := hmark_le b.val b.isLt; omega⟩
    (fun pre b _ m c _ ⟨hms, hc, hmle, hmiff⟩ => by
      simp only [run_wr, List.length_append, List.length_singleton]
      refine ⟨by simp [hms], by omega, ?_, ?_⟩
      · intro x hx; rw [getD_setIfInBounds]
        by_cases hxb : x = b.val
        · simp [hxb, hms, b.isLt]
        · simp only [hxb, false_and, ↓reduceIte]; exact hmle x hx
      · intro x; rw [getD_setIfInBounds]
        by_cases hxb : x.val = b.val
        · have hx_eq : x = b := Fin.ext hxb
          rw [hx_eq]; simp [hms, b.isLt]
        · have hx_ne : x ≠ b := fun h => hxb (congrArg Fin.val h)
          simp only [hxb, false_and, ↓reduceIte, hmiff x, List.mem_append, List.mem_singleton, hx_ne, or_false])
  obtain ⟨h1, h2, h3, h4⟩ := hL
  dsimp only [dnP, stamp] at h1 h2 h3 h4
  have hdnP_eq' : (if decide (p ∈ I'.verts a) then I'.down a p else []) = I'.down a p := hdnP_eq
  have hlen := imp_down_p_len_le hI hI' himp a
  have hlen_d : (if decide (p ∈ I'.verts a) then I'.down a p else []).length = (I'.down a p).length :=
    congrArg List.length hdnP_eq'
  exact ⟨h1, by omega, h3, fun b => by rw [h4 b, hdnP_eq']⟩

private abbrev hmDFSInnerBody (s : Array ℕ × Array Bool) (w : ℕ) : Prog (Array ℕ × Array Bool) := do
  let seen ← rd s.2 w true
  if seen then opn 1 s
  else
    let vis ← wr s.2 w true
    let stk ← push s.1 w
    pure (stk, vis)

private lemma hmDFSInner_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (a : Fin n) (l : List ℕ)
    (hl_own : ∀ w ∈ l, w < F.M ∧ F.own.getD w 0 = a.val)
    (stk0 : Array ℕ) (vis0 : Array Bool) (Popped : Finset (Fin F.M)) (c0 : ℕ)
    (hvis_sz : vis0.size = F.M)
    (hstk_nd : stk0.toList.Nodup)
    (hstk_own : ∀ x ∈ stk0.toList, x < F.M ∧ F.own.getD x 0 = a.val)
    (hstk_vis : ∀ x ∈ stk0.toList, vis0.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped)
    (hvis_iff : ∀ v : Fin F.M, F.own.getD v.val 0 = a.val →
      (vis0.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ stk0.toList)) :
    let res := (forL l (stk0, vis0) hmDFSInnerBody).run c0
    res.1.2.size = F.M ∧
    res.2 ≤ c0 + 4 * l.length ∧
    res.1.1.toList.Nodup ∧
    (∀ x ∈ res.1.1.toList, x < F.M ∧ F.own.getD x 0 = a.val) ∧
    (∀ x ∈ res.1.1.toList, res.1.2.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped) ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → res.1.2.getD v false = vis0.getD v false) ∧
    (∀ w ∈ l, res.1.2.getD w false = true) ∧
    (∀ v : Fin F.M, F.own.getD v.val 0 = a.val →
      (res.1.2.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ res.1.1.toList)) ∧
    (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → res.1.2.getD v.val false = true →
      vis0.getD v.val false = true ∨ v.val ∈ l) ∧
    (∀ v < F.M, vis0.getD v false = true → res.1.2.getD v false = true) := by
  exact forL_ind l (stk0, vis0) c0 hmDFSInnerBody
    (fun pre _ sv c =>
      sv.2.size = F.M ∧ c ≤ c0 + 4 * pre.length ∧ sv.1.toList.Nodup ∧
      (∀ x ∈ sv.1.toList, x < F.M ∧ F.own.getD x 0 = a.val) ∧
      (∀ x ∈ sv.1.toList, sv.2.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped) ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val → sv.2.getD v false = vis0.getD v false) ∧
      (∀ w ∈ pre, sv.2.getD w false = true) ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val →
        (sv.2.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ sv.1.toList)) ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → sv.2.getD v.val false = true →
        vis0.getD v.val false = true ∨ v.val ∈ pre) ∧
      (∀ v < F.M, vis0.getD v false = true → sv.2.getD v false = true))
    ⟨hvis_sz, by simp, hstk_nd, hstk_own, hstk_vis, fun _ _ _ => rfl, fun _ h => by simp at h,
      hvis_iff, fun _ _ h => Or.inl h, fun _ _ h => h⟩
    (fun pre w _ sv c hpre ⟨hsz, hc, hnd, hown, hvis, hother, hpre_v, hviff, hfrom, hmono⟩ => by
      have hw_l : w ∈ l := by rw [← hpre]; simp
      have ⟨hw_lt, hw_own⟩ := hl_own w hw_l
      have hget_eq : sv.2.getD w true = sv.2.getD w false := by simp [Array.getD, hsz, hw_lt]
      by_cases hseen : sv.2.getD w false = true
      · have hstep : (hmDFSInnerBody sv w).run (c + 1) = (sv, c + 3) := by
          simp only [hmDFSInnerBody, run_bind, run_rd, hget_eq, hseen, ↓reduceIte, run_opn]
        rw [hstep]
        refine ⟨hsz, by simp; omega, hnd, hown, hvis, hother, ?_, hviff, ?_, hmono⟩
        · intro x hx; rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hpre_v x hx
          · exact hseen
        · intro v hv hvt; rcases hfrom v hv hvt with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h)
      · have hseen_f : sv.2.getD w false = false := Bool.eq_false_iff.mpr hseen
        have hstep : (hmDFSInnerBody sv w).run (c + 1) = ((sv.1.push w, sv.2.setIfInBounds w true), c + 4) := by
          simp only [hmDFSInnerBody, run_bind, run_rd, hget_eq, hseen_f, Bool.false_eq_true,
            ↓reduceIte, run_wr, run_push, run_pure]
        rw [hstep]
        have hw_not_pop_stk : ⟨w, hw_lt⟩ ∉ Popped ∧ w ∉ sv.1.toList := by
          have := (hviff ⟨w, hw_lt⟩ hw_own).not.mp (by rw [hseen_f]; exact Bool.false_ne_true)
          push Not at this; exact this
        refine ⟨by simp [hsz], by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Array.toList_push, List.nodup_append]
          exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => by
            simp at hy; rw [hy] at hxy; rw [hxy] at hx; exact hw_not_pop_stk.2 hx⟩
        · intro x hx; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hown x hx
          · exact ⟨hw_lt, hw_own⟩
        · intro x hx; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rw [getD_setIfInBounds]
          rcases hx with hx | rfl
          · by_cases hxw : x = w
            · exact absurd (hxw ▸ hx) hw_not_pop_stk.2
            · simp only [hxw, false_and, ↓reduceIte]; exact hvis x hx
          · simp only [hsz, hw_lt, and_self, ↓reduceIte, true_and]; intro _; exact hw_not_pop_stk.1
        · intro v hv hvo; rw [getD_setIfInBounds]
          have hne : v ≠ w := fun h => hvo (h ▸ hw_own)
          simp only [hne, false_and, ↓reduceIte]; exact hother v hv hvo
        · intro x hx
          rw [getD_setIfInBounds]
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · by_cases hxw : x = w
            · simp [hxw, hsz, hw_lt]
            · simp [hxw, hpre_v x hx]
          · simp [hsz, hw_lt]
        · intro v hv; rw [getD_setIfInBounds, Array.toList_push, List.mem_append, List.mem_singleton]
          by_cases hvw : v.val = w
          · simp [hvw, hsz, hw_lt]
          · simp only [hvw, false_and, ↓reduceIte, hviff v hv, or_false]
        · intro v hv hvt; rw [getD_setIfInBounds] at hvt
          by_cases hvw : v.val = w
          · exact Or.inr (by rw [hvw]; simp)
          · simp only [hvw, false_and, ↓reduceIte] at hvt
            rcases hfrom v hv hvt with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_append_left _ h)
        · intro v hv hvt; rw [getD_setIfInBounds]
          by_cases hvw : v = w
          · simp [hvw, hsz, hw_lt]
          · simp [hvw, hmono v hv hvt])

private abbrev hmDFSBody (F : Flat) (mark : Array ℕ) (stamp : ℕ)
    (s : Array ℕ × Array Bool × Bool) : Prog (Option (Array ℕ × Array Bool × Bool)) := do
  let (top, stk) ← pop s.1
  match top with
  | none => pure none
  | some v => do
    let h ← rd F.gid v 0
    let mk ← rd mark h 0
    let outs ← rd F.upF v #[]
    let (stk, vis) ← forL outs.toList (stk, s.2.1) hmDFSInnerBody
    opn 1 (some (stk, vis, s.2.2 || decide (mk = stamp)))

private lemma phase3_q_dfs {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (a : Fin n) (fuel c0 stamp : ℕ)
    (hfuel : F.M < fuel)
    (mark : Array ℕ) (vis0 : Array Bool) (x0 : ℕ)
    (hx0_lt : x0 < F.M) (hx0_own : F.own.getD x0 0 = a.val)
    (hvis_sz : vis0.size = F.M)
    (hvis_a : ∀ v < F.M, F.own.getD v 0 = a.val → vis0.getD v false = false) :
    let vis1 := vis0.setIfInBounds x0 true
    let res := (whileF fuel (#[x0], vis1, false) (hmDFSBody F mark stamp)).run c0
    let m_a := (I.verts a).length
    let e_a := ((I.verts a).map fun b => (I.up a b).length).sum
    res.1.2.1.size = F.M ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → res.1.2.1.getD v false = vis0.getD v false) ∧
    res.2 ≤ c0 + 2 + 6 * m_a + 4 * e_a ∧
    (res.1.2.2 = true ↔
      ∃ v < F.M, F.own.getD v 0 = a.val ∧
        Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) x0 v ∧
        mark.getD (F.gid.getD v 0) 0 = stamp) := by
  let vis1 := vis0.setIfInBounds x0 true
  have ⟨hA_card, hA_sum⟩ := agentNodes_card_and_sum hI hF a
  set m_a := (I.verts a).length
  set e_a := ((I.verts a).map fun b => (I.up a b).length).sum
  let B := c0 + 6 * m_a + 4 * e_a
  let P_dfs : ℕ → (Array ℕ × Array Bool × Bool) → ℕ → Prop := fun m (stk, vis, hit) c =>
    ∃ Popped : Finset (Fin F.M),
      Popped ⊆ agentNodes F a ∧
      vis.size = F.M ∧
      stk.toList.Nodup ∧
      (∀ x ∈ stk.toList, x < F.M ∧ F.own.getD x 0 = a.val) ∧
      (∀ x ∈ stk.toList, vis.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped) ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val → vis.getD v false = vis0.getD v false) ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → (vis.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ stk.toList)) ∧
      vis.getD x0 false = true ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → vis.getD v.val false = true →
        Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) x0 v.val) ∧
      (∀ v ∈ Popped, ∀ w ∈ (F.upF.getD v.val #[]).toList, vis.getD w false = true) ∧
      (hit = true ↔ ∃ v ∈ Popped, mark.getD (F.gid.getD v.val 0) 0 = stamp) ∧
      c + 6 * (agentNodes F a \ Popped).card + 4 * (∑ v ∈ agentNodes F a \ Popped, (F.upF.getD v.val #[]).size) ≤ B ∧
      m = m_a - Popped.card
  let Q_dfs : (Array ℕ × Array Bool × Bool) → ℕ → Prop := fun (_, vis, hit) c =>
    vis.size = F.M ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → vis.getD v false = vis0.getD v false) ∧
    c ≤ B + 2 ∧
    (hit = true ↔ ∃ v < F.M, F.own.getD v 0 = a.val ∧
      Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) x0 v ∧
      mark.getD (F.gid.getD v 0) 0 = stamp)
  have hmain := whileF_ind P_dfs Q_dfs (hmDFSBody F mark stamp)
    (fun m (stk, vis, hit) c ⟨Popped, hPsub, hvis_s, hstk_nd, hstk_own, hstk_v, hother, hviff,
      hx0_v, hreach, hclosed, hhit, hcost, hm⟩ => by
      cases hb : stk.back? with
      | none =>
        have hst : (hmDFSBody F mark stamp (stk, vis, hit)).run (c + 1) = (none, c + 2) := by
          simp only [hmDFSBody, run_bind, run_pop, hb, run_pure]
        rw [hst]
        have hempty := (back?_none_iff stk).mp hb
        refine ⟨hvis_s, hother, by omega, ?_⟩
        rw [hhit]
        constructor
        · rintro ⟨v, hvP, hmk⟩
          have hv_own : F.own.getD v.val 0 = a.val := (Finset.mem_filter.mp (hPsub hvP)).2
          exact ⟨v.val, v.isLt, hv_own, hreach v hv_own ((hviff v hv_own).mpr (Or.inl hvP)), hmk⟩
        · rintro ⟨v, hv_lt, hv_own, hrt, hmk⟩
          have hv_vis : vis.getD v false = true := by
            clear hmk
            induction hrt with
            | refl => exact hx0_v
            | @tail y z hxy hyz ih =>
              have ⟨hy_lt, hy_o⟩ := reach_H_lt_own hF hx0_lt hxy
              have hy_own : F.own.getD y 0 = a.val := hy_o.trans hx0_own
              have hyP : ⟨y, hy_lt⟩ ∈ Popped := by
                rcases (hviff ⟨y, hy_lt⟩ hy_own).mp (ih hy_lt hy_own) with h | h
                · exact h
                · rw [hempty] at h; cases h
              exact hclosed ⟨y, hy_lt⟩ hyP z hyz
          have hvP : ⟨v, hv_lt⟩ ∈ Popped := by
            rcases (hviff ⟨v, hv_lt⟩ hv_own).mp hv_vis with h | h
            · exact h
            · rw [hempty] at h; cases h
          exact ⟨⟨v, hv_lt⟩, hvP, hmk⟩
      | some v =>
        have hlist := back?_some_toList stk v hb
        have hv_mem : v ∈ stk.toList := by rw [hlist]; simp
        have ⟨hv_lt, hv_own⟩ := hstk_own v hv_mem
        let vf : Fin F.M := ⟨v, hv_lt⟩
        have hv_not_P : vf ∉ Popped := (hstk_v v hv_mem).2 hv_lt
        have hv_not_pop : v ∉ stk.pop.toList := by
          rw [hlist, List.nodup_append] at hstk_nd
          intro hm'; exact hstk_nd.2.2 v hm' v (List.mem_cons_self ..) rfl
        have hpop_nd : stk.pop.toList.Nodup := (List.nodup_append.mp (hlist ▸ hstk_nd)).1
        have hpop_sub : ∀ x ∈ stk.pop.toList, x ∈ stk.toList := fun x hx => by
          rw [hlist]; exact List.mem_append_left _ hx
        have hP_ins_sub : insert vf Popped ⊆ agentNodes F a :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_own⟩, hPsub⟩
        have hinner := hmDFSInner_spec hF a (F.upF.getD v #[]).toList
          (fun w hw => ⟨(hF.upF_lt_own hv_lt hw).1, (hF.upF_lt_own hv_lt hw).2.trans hv_own⟩)
          stk.pop vis (insert vf Popped) (c + 5) hvis_s hpop_nd
          (fun x hx => hstk_own x (hpop_sub x hx))
          (fun x hx => ⟨(hstk_v x (hpop_sub x hx)).1, fun hxl hmem => by
            rcases Finset.mem_insert.mp hmem with heq | hmem
            · rw [show x = v from congrArg Fin.val heq] at hx; exact hv_not_pop hx
            · exact (hstk_v x (hpop_sub x hx)).2 hxl hmem⟩)
          (fun x hxo => by
            rw [hviff x hxo, hlist, List.mem_append, List.mem_singleton, Finset.mem_insert]
            constructor
            · rintro (h | h | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
              · exact Or.inl (Or.inl (Fin.ext h))
            · rintro ((rfl | h) | h)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl h
              · exact Or.inr (Or.inl h))
        obtain ⟨sv_new, c_in, hin_eq⟩ : ∃ a1 b1,
            (forL (F.upF.getD v #[]).toList (stk.pop, vis) hmDFSInnerBody).run (c + 5) = (a1, b1) := ⟨_, _, rfl⟩
        rw [hin_eq] at hinner; dsimp only at hinner
        obtain ⟨hvis_s', hc_in, hnd', hown', hvis', hother', hup_vis, hviff', hfrom', hmono'⟩ := hinner
        have hstep : (hmDFSBody F mark stamp (stk, vis, hit)).run (c + 1) =
            (some (sv_new.1, sv_new.2, hit || decide (mark.getD (F.gid.getD v 0) 0 = stamp)), c_in + 1) := by
          have hc5 : c + 1 + 1 + 1 + 1 + 1 = c + 5 := by omega
          rw [hmDFSBody, run_bind, run_pop, hb]
          dsimp only
          rw [run_bind, run_rd, run_bind, run_rd, run_bind, run_rd]
          dsimp only
          rw [hc5, run_bind, hin_eq]; simp only [run_opn]
        rw [hstep]
        have hcard_ins : (insert vf Popped).card = Popped.card + 1 := Finset.card_insert_of_notMem hv_not_P
        have hPcard_lt : Popped.card < m_a := by
          have := Finset.card_le_card hP_ins_sub; omega
        have hcard_sdiff : (agentNodes F a \ insert vf Popped).card + 1 = (agentNodes F a \ Popped).card := by
          have := sum_sdiff_insert (agentNodes F a) Popped vf
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_own⟩) hv_not_P (fun _ => 1)
          simpa using this
        have hsum_sdiff := sum_sdiff_insert (agentNodes F a) Popped vf
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_own⟩) hv_not_P (fun x => (F.upF.getD x.val #[]).size)
        have hv_reach : Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) x0 v :=
          hreach vf hv_own (hstk_v v hv_mem).1
        refine ⟨m_a - (insert vf Popped).card, by omega, insert vf Popped, hP_ins_sub,
          hvis_s', hnd', hown', hvis', fun u hu huo => (hother' u hu huo).trans (hother u hu huo),
          hviff', hmono' x0 hx0_lt hx0_v, ?_, ?_, ?_, ?_, rfl⟩
        · intro u huo huv
          rcases hfrom' u huo huv with h | h
          · exact hreach u huo h
          · exact Relation.ReflTransGen.tail hv_reach h
        · intro u hu w hw
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hup_vis w hw
          · have hwo : w < F.M := (hF.upF_lt_own u.isLt hw).1
            exact hmono' w hwo (hclosed u hu w hw)
        · simp only [Bool.or_eq_true, decide_eq_true_eq, hhit]
          constructor
          · rintro (⟨u, hu, hmk⟩ | hmk)
            · exact ⟨u, Finset.mem_insert_of_mem hu, hmk⟩
            · exact ⟨vf, Finset.mem_insert_self .., hmk⟩
          · rintro ⟨u, hu, hmk⟩
            rcases Finset.mem_insert.mp hu with rfl | hu
            · exact Or.inr hmk
            · exact Or.inl ⟨u, hu, hmk⟩
        · have hls : (F.upF.getD v #[]).toList.length = (F.upF.getD v #[]).size := Array.length_toList
          change (∑ x ∈ agentNodes F a \ insert vf Popped, (F.upF.getD x.val #[]).size) +
            (F.upF.getD v #[]).size = ∑ x ∈ agentNodes F a \ Popped, (F.upF.getD x.val #[]).size at hsum_sdiff
          omega)
    fuel m_a (#[x0], vis1, false) c0
    (by
      have hm_le : m_a ≤ F.M := by
        rw [← hA_card]
        calc (agentNodes F a).card ≤ (Finset.univ : Finset (Fin F.M)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = F.M := by simp
      omega)
    (⟨∅, Finset.empty_subset _, by simp [vis1, hvis_sz], by simp,
      fun x hx => by simp at hx; subst hx; exact ⟨hx0_lt, hx0_own⟩,
      fun x hx => by simp at hx; subst hx; simp [vis1, getD_setIfInBounds, hvis_sz, hx0_lt],
      fun v hv hvo => by
        rw [getD_setIfInBounds]; have hne : v ≠ x0 := fun h => hvo (h ▸ hx0_own)
        simp [hne],
      fun v hvo => by
        rw [getD_setIfInBounds]; by_cases hvx : v.val = x0
        · simp [hvx, hvis_sz, hx0_lt]
        · simp [hvx, hvis_a v.val v.isLt hvo],
      by simp [vis1, getD_setIfInBounds, hvis_sz, hx0_lt],
      fun v hvo hv1 => by
        rw [getD_setIfInBounds] at hv1
        by_cases hvx : v.val = x0
        · rw [hvx]
        · simp [hvx, hvis_a v.val v.isLt hvo] at hv1,
      (fun _ h => by cases h), by simp,
      (by simp only [Finset.sdiff_empty, hA_card, hA_sum]; exact le_rfl), by simp⟩)
  dsimp only [vis1] at hmain
  exact ⟨hmain.1, hmain.2.1, by omega, hmain.2.2.2⟩

private abbrev hmRegInnerBody (s : Array Bool × Array ℕ) (w : ℕ) : Prog (Array Bool × Array ℕ) := do
  let seen ← rd s.1 w true
  if seen then opn 1 s
  else
    let inReg ← wr s.1 w true
    let stk ← push s.2 w
    pure (inReg, stk)

private lemma hmRegInner_spec {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (a : Fin n) (l : List ℕ)
    (hl_own : ∀ w ∈ l, w < F.M ∧ F.own.getD w 0 = a.val)
    (inReg0 : Array Bool) (stk0 : Array ℕ) (Popped : Finset (Fin F.M)) (c0 : ℕ)
    (hir_sz : inReg0.size = F.M)
    (hstk_nd : stk0.toList.Nodup)
    (hstk_own : ∀ x ∈ stk0.toList, x < F.M ∧ F.own.getD x 0 = a.val)
    (hstk_ir : ∀ x ∈ stk0.toList, inReg0.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped)
    (hir_iff : ∀ v : Fin F.M, F.own.getD v.val 0 = a.val →
      (inReg0.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ stk0.toList)) :
    let res := (forL l (inReg0, stk0) hmRegInnerBody).run c0
    res.1.1.size = F.M ∧
    res.2 ≤ c0 + 4 * l.length ∧
    res.1.2.toList.Nodup ∧
    (∀ x ∈ res.1.2.toList, x < F.M ∧ F.own.getD x 0 = a.val) ∧
    (∀ x ∈ res.1.2.toList, res.1.1.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped) ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → res.1.1.getD v false = inReg0.getD v false) ∧
    (∀ w ∈ l, res.1.1.getD w false = true) ∧
    (∀ v : Fin F.M, F.own.getD v.val 0 = a.val →
      (res.1.1.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ res.1.2.toList)) ∧
    (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → res.1.1.getD v.val false = true →
      inReg0.getD v.val false = true ∨ v.val ∈ l) ∧
    (∀ v < F.M, inReg0.getD v false = true → res.1.1.getD v false = true) := by
  exact forL_ind l (inReg0, stk0) c0 hmRegInnerBody
    (fun pre _ rs c =>
      rs.1.size = F.M ∧ c ≤ c0 + 4 * pre.length ∧ rs.2.toList.Nodup ∧
      (∀ x ∈ rs.2.toList, x < F.M ∧ F.own.getD x 0 = a.val) ∧
      (∀ x ∈ rs.2.toList, rs.1.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped) ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val → rs.1.getD v false = inReg0.getD v false) ∧
      (∀ w ∈ pre, rs.1.getD w false = true) ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val →
        (rs.1.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ rs.2.toList)) ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → rs.1.getD v.val false = true →
        inReg0.getD v.val false = true ∨ v.val ∈ pre) ∧
      (∀ v < F.M, inReg0.getD v false = true → rs.1.getD v false = true))
    ⟨hir_sz, by simp, hstk_nd, hstk_own, hstk_ir, fun _ _ _ => rfl, fun _ h => by simp at h,
      hir_iff, fun _ _ h => Or.inl h, fun _ _ h => h⟩
    (fun pre w _ rs c hpre ⟨hsz, hc, hnd, hown, hir, hother, hpre_v, hviff, hfrom, hmono⟩ => by
      have hw_l : w ∈ l := by rw [← hpre]; simp
      have ⟨hw_lt, hw_own⟩ := hl_own w hw_l
      have hget_eq : rs.1.getD w true = rs.1.getD w false := by simp [Array.getD, hsz, hw_lt]
      by_cases hseen : rs.1.getD w false = true
      · have hstep : (hmRegInnerBody rs w).run (c + 1) = (rs, c + 3) := by
          simp only [hmRegInnerBody, run_bind, run_rd, hget_eq, hseen, ↓reduceIte, run_opn]
        rw [hstep]
        refine ⟨hsz, by simp; omega, hnd, hown, hir, hother, ?_, hviff, ?_, hmono⟩
        · intro x hx; rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hpre_v x hx
          · exact hseen
        · intro v hv hvt; rcases hfrom v hv hvt with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_append_left _ h)
      · have hseen_f : rs.1.getD w false = false := Bool.eq_false_iff.mpr hseen
        have hstep : (hmRegInnerBody rs w).run (c + 1) = ((rs.1.setIfInBounds w true, rs.2.push w), c + 4) := by
          simp only [hmRegInnerBody, run_bind, run_rd, hget_eq, hseen_f, Bool.false_eq_true,
            ↓reduceIte, run_wr, run_push, run_pure]
        rw [hstep]
        have hw_not_pop_stk : ⟨w, hw_lt⟩ ∉ Popped ∧ w ∉ rs.2.toList := by
          have := (hviff ⟨w, hw_lt⟩ hw_own).not.mp (by rw [hseen_f]; exact Bool.false_ne_true)
          push Not at this; exact this
        refine ⟨by simp [hsz], by simp; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [Array.toList_push, List.nodup_append]
          exact ⟨hnd, List.nodup_singleton _, fun x hx y hy hxy => by
            simp at hy; rw [hy] at hxy; rw [hxy] at hx; exact hw_not_pop_stk.2 hx⟩
        · intro x hx; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hown x hx
          · exact ⟨hw_lt, hw_own⟩
        · intro x hx; rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rw [getD_setIfInBounds]
          rcases hx with hx | rfl
          · by_cases hxw : x = w
            · exact absurd (hxw ▸ hx) hw_not_pop_stk.2
            · simp only [hxw, false_and, ↓reduceIte]; exact hir x hx
          · simp only [hsz, hw_lt, and_self, ↓reduceIte, true_and]; intro _; exact hw_not_pop_stk.1
        · intro v hv hvo; rw [getD_setIfInBounds]
          have hne : v ≠ w := fun h => hvo (h ▸ hw_own)
          simp only [hne, false_and, ↓reduceIte]; exact hother v hv hvo
        · intro x hx
          rw [getD_setIfInBounds]
          rw [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · by_cases hxw : x = w
            · simp [hxw, hsz, hw_lt]
            · simp [hxw, hpre_v x hx]
          · simp [hsz, hw_lt]
        · intro v hv; rw [getD_setIfInBounds, Array.toList_push, List.mem_append, List.mem_singleton]
          by_cases hvw : v.val = w
          · simp [hvw, hsz, hw_lt]
          · simp only [hvw, false_and, ↓reduceIte, hviff v hv, or_false]
        · intro v hv hvt; rw [getD_setIfInBounds] at hvt
          by_cases hvw : v.val = w
          · exact Or.inr (by rw [hvw]; simp)
          · simp only [hvw, false_and, ↓reduceIte] at hvt
            rcases hfrom v hv hvt with h | h
            · exact Or.inl h
            · exact Or.inr (List.mem_append_left _ h)
        · intro v hv hvt; rw [getD_setIfInBounds]
          by_cases hvw : v = w
          · simp [hvw, hsz, hw_lt]
          · simp [hvw, hmono v hv hvt])

private abbrev hmRegBody (F : Flat)
    (s : Array ℕ × Array Bool × Array ℕ) : Prog (Option (Array ℕ × Array Bool × Array ℕ)) := do
  let (top, stk) ← pop s.1
  match top with
  | none => pure none
  | some v => do
    let region ← push s.2.2 v
    let outs ← rd F.upF v #[]
    let (inReg, stk) ← forL outs.toList (s.2.1, stk) hmRegInnerBody
    pure (some (stk, inReg, region))

private lemma phase4_region_dfs {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (a : Fin n) (fuel c0 : ℕ)
    (hfuel : F.M < fuel)
    (inReg0 : Array Bool) (outs0 : Array ℕ)
    (hir_sz : inReg0.size = F.M)
    (hir_a : ∀ v < F.M, F.own.getD v 0 = a.val → inReg0.getD v false = false)
    (houts_own : ∀ w ∈ outs0.toList, w < F.M ∧ F.own.getD w 0 = a.val)
    (houts_sz : outs0.size ≤ (I.verts a).length) :
    let res1 := (forL outs0.toList (inReg0, #[]) hmRegInnerBody).run c0
    let res2 := (whileF fuel (res1.1.2, res1.1.1, #[]) (hmRegBody F)).run res1.2
    let m_a := (I.verts a).length
    let e_a := ((I.verts a).map fun b => (I.up a b).length).sum
    res2.1.2.1.size = F.M ∧
    res2.2 ≤ c0 + 2 + 8 * m_a + 4 * e_a ∧
    res2.1.2.2.toList.Nodup ∧
    res2.1.2.2.size ≤ m_a ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → res2.1.2.1.getD v false = inReg0.getD v false) ∧
    (∀ v, v ∈ res2.1.2.2.toList ↔ v < F.M ∧ F.own.getD v 0 = a.val ∧ res2.1.2.1.getD v false = true) ∧
    (∀ v < F.M, F.own.getD v 0 = a.val →
      (res2.1.2.1.getD v false = true ↔
        ∃ w ∈ outs0.toList, Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) w v)) := by
  have ⟨hA_card, hA_sum⟩ := agentNodes_card_and_sum hI hF a
  set m_a := (I.verts a).length
  set e_a := ((I.verts a).map fun b => (I.up a b).length).sum
  have h1 := hmRegInner_spec hF a outs0.toList houts_own inReg0 #[] ∅ c0 hir_sz
    (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun v hv => by simp [hir_a v.val v.isLt hv])
  obtain ⟨⟨inReg1, stk1⟩, c1, h1_eq⟩ : ∃ ab c1,
      (forL outs0.toList (inReg0, #[]) hmRegInnerBody).run c0 = (ab, c1) := ⟨⟨_, _⟩, _, rfl⟩
  rw [h1_eq] at h1; dsimp only at h1
  obtain ⟨hir1_sz, hc1, hstk1_nd, hstk1_own, hstk1_ir, hother1, houts_ir1, hir1_iff, hfrom1, _⟩ := h1
  let B := c1 + 4 * m_a + 4 * e_a
  let P_reg : ℕ → (Array ℕ × Array Bool × Array ℕ) → ℕ → Prop := fun m (stk, inReg, region) c =>
    ∃ Popped : Finset (Fin F.M),
      Popped ⊆ agentNodes F a ∧
      inReg.size = F.M ∧
      stk.toList.Nodup ∧
      region.toList.Nodup ∧
      (∀ v, v ∈ region.toList ↔ ∃ hv : v < F.M, ⟨v, hv⟩ ∈ Popped) ∧
      (∀ x ∈ stk.toList, x < F.M ∧ F.own.getD x 0 = a.val) ∧
      (∀ x ∈ stk.toList, inReg.getD x false = true ∧ ∀ hx : x < F.M, ⟨x, hx⟩ ∉ Popped) ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val → inReg.getD v false = inReg0.getD v false) ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → (inReg.getD v.val false = true ↔ v ∈ Popped ∨ v.val ∈ stk.toList)) ∧
      (∀ w ∈ outs0.toList, inReg.getD w false = true) ∧
      (∀ v : Fin F.M, F.own.getD v.val 0 = a.val → inReg.getD v.val false = true →
        ∃ w ∈ outs0.toList, Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) w v.val) ∧
      (∀ v ∈ Popped, ∀ w ∈ (F.upF.getD v.val #[]).toList, inReg.getD w false = true) ∧
      c + 4 * (agentNodes F a \ Popped).card + 4 * (∑ v ∈ agentNodes F a \ Popped, (F.upF.getD v.val #[]).size) ≤ B ∧
      m = m_a - Popped.card
  let Q_reg : (Array ℕ × Array Bool × Array ℕ) → ℕ → Prop := fun (_, inReg, region) c =>
    inReg.size = F.M ∧
    c ≤ B + 2 ∧
    region.toList.Nodup ∧
    region.size ≤ m_a ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → inReg.getD v false = inReg0.getD v false) ∧
    (∀ v, v ∈ region.toList ↔ v < F.M ∧ F.own.getD v 0 = a.val ∧ inReg.getD v false = true) ∧
    (∀ v < F.M, F.own.getD v 0 = a.val →
      (inReg.getD v false = true ↔
        ∃ w ∈ outs0.toList, Relation.ReflTransGen (fun x y => y ∈ (F.upF.getD x #[]).toList) w v))
  have hmain := whileF_ind P_reg Q_reg (hmRegBody F)
    (fun m (stk, inReg, region) c ⟨Popped, hPsub, hir_s, hstk_nd, hreg_nd, hreg_iff,
      hstk_own, hstk_ir, hother, hir_iff, houts_ir, hreach, hclosed, hcost, hm⟩ => by
      cases hb : stk.back? with
      | none =>
        have hst : (hmRegBody F (stk, inReg, region)).run (c + 1) = (none, c + 2) := by
          simp only [hmRegBody, run_bind, run_pop, hb, run_pure]
        rw [hst]
        have hempty := (back?_none_iff stk).mp hb
        have hreg_sz : region.size ≤ m_a := by
          have hcard : region.toList.toFinset.card ≤ Popped.card := by
            have hsub : (region.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin F.M))
                (fun x hx => ((hreg_iff x).mp hx).1)).toFinset ⊆ Popped := by
              intro u hu; simp only [List.mem_toFinset, List.mem_pmap] at hu
              obtain ⟨x, hx, rfl⟩ := hu; exact ((hreg_iff x).mp hx).2
            have hndp : (region.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin F.M))
                (fun x hx => ((hreg_iff x).mp hx).1)).Nodup :=
              List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hreg_nd
            have hc := Finset.card_le_card hsub
            rw [List.toFinset_card_of_nodup hndp, List.length_pmap] at hc
            rwa [List.toFinset_card_of_nodup hreg_nd]
          have hP_le : Popped.card ≤ m_a := by rw [← hA_card]; exact Finset.card_le_card hPsub
          rw [List.toFinset_card_of_nodup hreg_nd, Array.length_toList] at hcard; omega
        refine ⟨hir_s, by omega, hreg_nd, hreg_sz, hother, ?_, ?_⟩
        · intro v; rw [hreg_iff v]
          constructor
          · rintro ⟨hv, hvP⟩
            have hown : F.own.getD v 0 = a.val := (Finset.mem_filter.mp (hPsub hvP)).2
            exact ⟨hv, hown, (hir_iff ⟨v, hv⟩ hown).mpr (Or.inl hvP)⟩
          · rintro ⟨hv, hown, hirv⟩
            rcases (hir_iff ⟨v, hv⟩ hown).mp hirv with h | h
            · exact ⟨hv, h⟩
            · rw [hempty] at h; cases h
        · intro v hv hown
          constructor
          · exact hreach ⟨v, hv⟩ hown
          · rintro ⟨w, hw, hrt⟩
            have ⟨hw_lt, hw_own⟩ := houts_own w hw
            induction hrt with
            | refl => exact houts_ir w hw
            | @tail y z hwy hyz ih =>
              have ⟨hy_lt, hy_o⟩ := reach_H_lt_own hF hw_lt hwy
              have hy_own : F.own.getD y 0 = a.val := hy_o.trans hw_own
              have hyP : ⟨y, hy_lt⟩ ∈ Popped := by
                rcases (hir_iff ⟨y, hy_lt⟩ hy_own).mp (ih hy_lt hy_own) with h | h
                · exact h
                · rw [hempty] at h; cases h
              exact hclosed ⟨y, hy_lt⟩ hyP z hyz
      | some v =>
        have hlist := back?_some_toList stk v hb
        have hv_mem : v ∈ stk.toList := by rw [hlist]; simp
        have ⟨hv_lt, hv_own⟩ := hstk_own v hv_mem
        let vf : Fin F.M := ⟨v, hv_lt⟩
        have hv_not_P : vf ∉ Popped := (hstk_ir v hv_mem).2 hv_lt
        have hv_not_pop : v ∉ stk.pop.toList := by
          rw [hlist, List.nodup_append] at hstk_nd
          intro hm'; exact hstk_nd.2.2 v hm' v (List.mem_cons_self ..) rfl
        have hv_not_reg : v ∉ region.toList := fun hm' => hv_not_P ((hreg_iff v).mp hm').2
        have hpop_nd : stk.pop.toList.Nodup := (List.nodup_append.mp (hlist ▸ hstk_nd)).1
        have hpop_sub : ∀ x ∈ stk.pop.toList, x ∈ stk.toList := fun x hx => by
          rw [hlist]; exact List.mem_append_left _ hx
        have hP_ins_sub : insert vf Popped ⊆ agentNodes F a :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_own⟩, hPsub⟩
        have hinner := hmRegInner_spec hF a (F.upF.getD v #[]).toList
          (fun w hw => ⟨(hF.upF_lt_own hv_lt hw).1, (hF.upF_lt_own hv_lt hw).2.trans hv_own⟩)
          inReg stk.pop (insert vf Popped) (c + 4) hir_s hpop_nd
          (fun x hx => hstk_own x (hpop_sub x hx))
          (fun x hx => ⟨(hstk_ir x (hpop_sub x hx)).1, fun hxl hmem => by
            rcases Finset.mem_insert.mp hmem with heq | hmem
            · rw [show x = v from congrArg Fin.val heq] at hx; exact hv_not_pop hx
            · exact (hstk_ir x (hpop_sub x hx)).2 hxl hmem⟩)
          (fun x hxo => by
            rw [hir_iff x hxo, hlist, List.mem_append, List.mem_singleton, Finset.mem_insert]
            constructor
            · rintro (h | h | h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr h
              · exact Or.inl (Or.inl (Fin.ext h))
            · rintro ((rfl | h) | h)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl h
              · exact Or.inr (Or.inl h))
        obtain ⟨rs_new, c_in, hin_eq⟩ : ∃ a1 b1,
            (forL (F.upF.getD v #[]).toList (inReg, stk.pop) hmRegInnerBody).run (c + 4) = (a1, b1) := ⟨_, _, rfl⟩
        rw [hin_eq] at hinner; dsimp only at hinner
        obtain ⟨hir_s', hc_in, hnd', hown', hir', hother', hup_ir, hir_iff', hfrom', hmono'⟩ := hinner
        have hstep : (hmRegBody F (stk, inReg, region)).run (c + 1) =
            (some (rs_new.2, rs_new.1, region.push v), c_in) := by
          have hc4 : c + 1 + 1 + 1 + 1 = c + 4 := by omega
          simp only [hmRegBody, run_bind, run_pop, hb, run_push, run_rd, hc4, hin_eq, run_pure]
        rw [hstep]
        have hcard_ins : (insert vf Popped).card = Popped.card + 1 := Finset.card_insert_of_notMem hv_not_P
        have hPcard_lt : Popped.card < m_a := by have := Finset.card_le_card hP_ins_sub; omega
        have hcard_sdiff : (agentNodes F a \ insert vf Popped).card + 1 = (agentNodes F a \ Popped).card := by
          have := sum_sdiff_insert (agentNodes F a) Popped vf
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_own⟩) hv_not_P (fun _ => 1)
          simpa using this
        have hsum_sdiff := sum_sdiff_insert (agentNodes F a) Popped vf
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_own⟩) hv_not_P (fun x => (F.upF.getD x.val #[]).size)
        have ⟨w0, hw0, hw0_reach⟩ := hreach vf hv_own (hstk_ir v hv_mem).1
        refine ⟨m_a - (insert vf Popped).card, by omega, insert vf Popped, hP_ins_sub,
          hir_s', hnd', ?_, ?_, hown', hir', fun u hu huo => (hother' u hu huo).trans (hother u hu huo),
          hir_iff', fun w hw => hmono' w (houts_own w hw).1 (houts_ir w hw), ?_, ?_, ?_, rfl⟩
        · rw [Array.toList_push, List.nodup_append]
          exact ⟨hreg_nd, List.nodup_singleton _, fun x hx y hy hxy => by
            simp at hy; rw [hy] at hxy; rw [hxy] at hx; exact hv_not_reg hx⟩
        · intro x; rw [Array.toList_push, List.mem_append, List.mem_singleton, hreg_iff x]
          constructor
          · rintro (⟨hx, hP⟩ | rfl)
            · exact ⟨hx, Finset.mem_insert_of_mem hP⟩
            · exact ⟨hv_lt, Finset.mem_insert_self ..⟩
          · rintro ⟨hx, hP⟩
            rcases Finset.mem_insert.mp hP with heq | hP
            · exact Or.inr (congrArg Fin.val heq)
            · exact Or.inl ⟨hx, hP⟩
        · intro u huo huv
          rcases hfrom' u huo huv with h | h
          · exact hreach u huo h
          · exact ⟨w0, hw0, Relation.ReflTransGen.tail hw0_reach h⟩
        · intro u hu w hw
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hup_ir w hw
          · exact hmono' w (hF.upF_lt_own u.isLt hw).1 (hclosed u hu w hw)
        · have hls : (F.upF.getD v #[]).toList.length = (F.upF.getD v #[]).size := Array.length_toList
          change (∑ x ∈ agentNodes F a \ insert vf Popped, (F.upF.getD x.val #[]).size) +
            (F.upF.getD v #[]).size = ∑ x ∈ agentNodes F a \ Popped, (F.upF.getD x.val #[]).size at hsum_sdiff
          omega)
    fuel m_a (stk1, inReg1, #[]) c1
    (by
      have hm_le : m_a ≤ F.M := by
        rw [← hA_card]
        calc (agentNodes F a).card ≤ (Finset.univ : Finset (Fin F.M)).card := Finset.card_le_card (Finset.subset_univ _)
          _ = F.M := by simp
      omega)
    (⟨∅, Finset.empty_subset _, hir1_sz, hstk1_nd, by simp, fun _ => by simp,
      hstk1_own, hstk1_ir, hother1, hir1_iff, houts_ir1,
      fun u huo huv => by
        rcases hfrom1 u huo huv with h | h
        · rw [hir_a u.val u.isLt huo] at h; cases h
        · exact ⟨u.val, h, Relation.ReflTransGen.refl⟩,
      (fun _ h => by cases h),
      (by simp only [Finset.sdiff_empty, hA_card, hA_sum]; exact le_rfl), by simp⟩)
  rw [h1_eq]; dsimp only
  obtain ⟨h_sz, h_c, h_nd, h_rsz, h_oth, h_reg, h_iff⟩ := hmain
  have hol : outs0.toList.length = outs0.size := Array.length_toList
  exact ⟨h_sz, by omega, h_nd, h_rsz, h_oth, h_reg, h_iff⟩

private abbrev hmIncr (cnt : Array ℕ) (w : ℕ) : Prog (Array ℕ) := do
  let c ← rd cnt w 0
  wr cnt w (c + 1)

private lemma hmIncr_loop_spec {n : ℕ} {F : Flat}
    (a : Fin n) (l : List ℕ) (hl_nd : l.Nodup)
    (hl_own : ∀ w ∈ l, w < F.M ∧ F.own.getD w 0 = a.val)
    (cnt0 : Array ℕ) (hcnt_sz : cnt0.size = F.M) (c0 : ℕ) :
    let res := (forL l cnt0 hmIncr).run c0
    res.1.size = F.M ∧
    res.2 = c0 + 3 * l.length ∧
    (∀ v < F.M, res.1.getD v 0 = cnt0.getD v 0 + if v ∈ l then 1 else 0) := by
  exact forL_ind l cnt0 c0 hmIncr
    (fun pre _ cnt c =>
      cnt.size = F.M ∧ c = c0 + 3 * pre.length ∧
      ∀ v < F.M, cnt.getD v 0 = cnt0.getD v 0 + if v ∈ pre then 1 else 0)
    ⟨hcnt_sz, by simp, fun _ _ => by simp⟩
    (fun pre w _ cnt c hpre ⟨hsz, hc, hget⟩ => by
      have hw_l : w ∈ l := by rw [← hpre]; simp
      have ⟨hw_lt, _⟩ := hl_own w hw_l
      have hw_not_pre : w ∉ pre := by
        have hnd := hl_nd; rw [← hpre] at hnd
        intro hm; exact (List.nodup_append.mp hnd).2.2 w hm w (List.mem_cons_self ..) rfl
      have hstep : (hmIncr cnt w).run (c + 1) = (cnt.setIfInBounds w (cnt.getD w 0 + 1), c + 3) := by
        simp only [hmIncr, run_bind, run_rd, run_wr]
      rw [hstep]
      refine ⟨by simp [hsz], by simp; omega, fun v hv => ?_⟩
      rw [getD_setIfInBounds]
      simp only [List.mem_append, List.mem_singleton]
      by_cases hvw : v = w
      · subst hvw; simp [hsz, hw_lt, hget v hv, hw_not_pre]
      · simp [hvw, hget v hv])

private lemma phase5_cnt_inL {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (a : Fin n)
    (outs0 region : Array ℕ) (inReg : Array Bool) (cnt0 : Array ℕ) (inL0 : Array (Array ℕ)) (c0 : ℕ)
    (houts_nd : outs0.toList.Nodup)
    (houts_own : ∀ w ∈ outs0.toList, w < F.M ∧ F.own.getD w 0 = a.val)
    (houts_sz : outs0.size ≤ (I.verts a).length)
    (hreg_nd : region.toList.Nodup)
    (hreg_iff : ∀ v, v ∈ region.toList ↔ v < F.M ∧ F.own.getD v 0 = a.val ∧ inReg.getD v false = true)
    (hcnt_sz : cnt0.size = F.M)
    (hcnt_zero : ∀ v < F.M, F.own.getD v 0 = a.val → cnt0.getD v 0 = 0)
    (hinL_sz : inL0.size = n) :
    let res1 := (forL outs0.toList cnt0 hmIncr).run c0
    let bodyCnt := fun (cnt : Array ℕ) (v : ℕ) => do
      let outs ← rd F.upF v #[]
      forL outs.toList cnt hmIncr
    let res2 := (forL region.toList res1.1 bodyCnt).run res1.2
    let bodyInL := fun (inL : Array (Array ℕ)) (v : ℕ) => do
      let h ← rd F.gid v 0
      pushAt inL h v
    let res3 := (forL region.toList inL0 bodyInL).run res2.2
    let m_a := (I.verts a).length
    let e_a := ((I.verts a).map fun b => (I.up a b).length).sum
    res2.1.size = F.M ∧ res3.1.size = n ∧
    res3.2 ≤ c0 + 8 * m_a + 3 * e_a ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val → res2.1.getD v 0 = cnt0.getD v 0) ∧
    (∀ v < F.M, F.own.getD v 0 = a.val → inReg.getD v false = true →
      res2.1.getD v 0 =
        (if v ∈ outs0.toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => inReg.getD u false)).length) ∧
    (∀ u < n, ∃ added : List ℕ,
      (res3.1.getD u #[]).toList = (inL0.getD u #[]).toList ++ added ∧
      added.Nodup ∧
      ∀ v, v ∈ added ↔ v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = u ∧ inReg.getD v false = true) := by
  have ⟨hA_card, hA_sum⟩ := agentNodes_card_and_sum hI hF a
  set m_a := (I.verts a).length
  set e_a := ((I.verts a).map fun b => (I.up a b).length).sum
  have h1 := hmIncr_loop_spec a outs0.toList houts_nd houts_own cnt0 hcnt_sz c0
  obtain ⟨cnt1, c1, h1_eq⟩ : ∃ x y, (forL outs0.toList cnt0 hmIncr).run c0 = (x, y) := ⟨_, _, rfl⟩
  rw [h1_eq] at h1; dsimp only at h1
  obtain ⟨hcnt1_sz, hc1, hcnt1_get⟩ := h1
  let bodyCnt := fun (cnt : Array ℕ) (v : ℕ) => do
    let outs ← rd F.upF v #[]
    forL outs.toList cnt hmIncr
  have h2 := forL_ind region.toList cnt1 c1 bodyCnt
    (fun pre _ cnt c =>
      cnt.size = F.M ∧
      c = c1 + 2 * pre.length + 3 * (pre.map fun v => (F.upF.getD v #[]).size).sum ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val → cnt.getD v 0 = cnt0.getD v 0) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val →
        cnt.getD v 0 =
          (if v ∈ outs0.toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => decide (u ∈ pre))).length))
    ⟨hcnt1_sz, by simp,
      fun v hv hvo => by
        rw [hcnt1_get v hv]
        have hnot : v ∉ outs0.toList := fun hm => hvo (houts_own v hm).2
        simp [hnot],
      fun v hv hvo => by rw [hcnt1_get v hv, hcnt_zero v hv hvo]; simp⟩
    (fun pre v _ cnt c hpre ⟨hsz, hc, hoth, hget⟩ => by
      have hv_reg : v ∈ region.toList := by rw [← hpre]; simp
      have ⟨hv_lt, hv_own, _⟩ := (hreg_iff v).mp hv_reg
      have hv_not_pre : v ∉ pre := by
        have hnd := hreg_nd; rw [← hpre] at hnd
        intro hm; exact (List.nodup_append.mp hnd).2.2 v hm v (List.mem_cons_self ..) rfl
      have hin := hmIncr_loop_spec a (F.upF.getD v #[]).toList (hF.upF_nodup v hv_lt)
        (fun w hw => ⟨(hF.upF_lt_own hv_lt hw).1, (hF.upF_lt_own hv_lt hw).2.trans hv_own⟩)
        cnt hsz (c + 2)
      obtain ⟨cnt', c', hin_eq⟩ : ∃ x y,
          (forL (F.upF.getD v #[]).toList cnt hmIncr).run (c + 2) = (x, y) := ⟨_, _, rfl⟩
      rw [hin_eq] at hin; dsimp only at hin
      obtain ⟨hsz', hc', hget'⟩ := hin
      have hstep : (bodyCnt cnt v).run (c + 1) = (cnt', c') := by
        have hc2 : c + 1 + 1 = c + 2 := by omega
        simp only [bodyCnt, run_bind, run_rd, hc2, hin_eq]
      rw [hstep]
      have hls : (F.upF.getD v #[]).toList.length = (F.upF.getD v #[]).size := Array.length_toList
      refine ⟨hsz', by
          simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
            List.sum_append, List.sum_singleton]
          omega, ?_, ?_⟩
      · intro w hw hwo
        rw [hget' w hw, hoth w hw hwo]
        have hnot : w ∉ (F.upF.getD v #[]).toList := fun hm => hwo ((hF.upF_lt_own hv_lt hm).2.trans hv_own)
        rw [if_neg hnot]; omega
      · intro w hw hwo
        rw [hget' w hw, hget w hw hwo]
        have hdn_nd : (F.dnF.getD w #[]).toList.Nodup := hF.dnF_nodup w hw
        have hmem_iff : w ∈ (F.upF.getD v #[]).toList ↔ v ∈ (F.dnF.getD w #[]).toList := by
          rw [hF.dnF_mem v hv_lt w]; exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩
        have hfilt_len :
            ((F.dnF.getD w #[]).toList.filter (fun u => decide (u ∈ pre ++ [v]))).length =
            ((F.dnF.getD w #[]).toList.filter (fun u => decide (u ∈ pre))).length +
              if v ∈ (F.dnF.getD w #[]).toList then 1 else 0 := by
          clear hget hget' hsz hsz' hc hc' hoth
          generalize (F.dnF.getD w #[]).toList = dl at hdn_nd ⊢
          induction dl with
          | nil => simp
          | cons u us ih =>
            rw [List.nodup_cons] at hdn_nd
            rw [List.filter_cons, List.filter_cons]
            have hih := ih hdn_nd.2
            by_cases huv : u = v
            · subst huv
              have hv_us : u ∉ us := hdn_nd.1
              have h1 : decide (u ∈ pre ++ [u]) = true := by simp
              have h2 : decide (u ∈ pre) = false := decide_eq_false hv_not_pre
              rw [h1, h2]
              simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, List.mem_cons, true_or]
              rw [if_neg hv_us] at hih
              omega
            · have hmem_cons : (v ∈ u :: us) ↔ (v ∈ us) := by simp [Ne.symm huv]
              by_cases hup : u ∈ pre
              · have h1 : decide (u ∈ pre ++ [v]) = true := by simp [hup]
                have h2 : decide (u ∈ pre) = true := decide_eq_true hup
                rw [h1, h2]
                simp only [↓reduceIte, List.length_cons, hmem_cons]
                omega
              · have h1 : decide (u ∈ pre ++ [v]) = false := by simp [hup, huv]
                have h2 : decide (u ∈ pre) = false := decide_eq_false hup
                rw [h1, h2]
                simp only [Bool.false_eq_true, ↓reduceIte, hmem_cons]
                exact hih
        rw [hfilt_len]
        by_cases hm : v ∈ (F.dnF.getD w #[]).toList
        · rw [if_pos (hmem_iff.mpr hm), if_pos hm]; omega
        · rw [if_neg (fun h => hm (hmem_iff.mp h)), if_neg hm]; omega)
  obtain ⟨cnt2, c2, h2_eq⟩ : ∃ x y, (forL region.toList cnt1 bodyCnt).run c1 = (x, y) := ⟨_, _, rfl⟩
  rw [h2_eq] at h2; dsimp only at h2
  obtain ⟨hcnt2_sz, hc2, hcnt2_oth, hcnt2_get⟩ := h2
  let bodyInL := fun (inL : Array (Array ℕ)) (v : ℕ) => do
    let h ← rd F.gid v 0
    pushAt inL h v
  have h3 := forL_ind region.toList inL0 c2 bodyInL
    (fun pre _ inL c =>
      inL.size = n ∧ c = c2 + 3 * pre.length ∧
      ∀ u < n, (inL.getD u #[]).toList =
        (inL0.getD u #[]).toList ++ pre.filter (fun v => decide (F.gid.getD v 0 = u)))
    ⟨hinL_sz, by simp, fun u _ => by simp⟩
    (fun pre v _ inL c hpre ⟨hsz, hc, hget⟩ => by
      have hv_reg : v ∈ region.toList := by rw [← hpre]; simp
      have ⟨hv_lt, _, _⟩ := (hreg_iff v).mp hv_reg
      have hgv_lt : F.gid.getD v 0 < n := hF.gid_lt hv_lt
      have hstep : (bodyInL inL v).run (c + 1) = (inL.modify (F.gid.getD v 0) (·.push v), c + 3) := by
        simp only [bodyInL, run_bind, run_rd, run_pushAt]
      rw [hstep]
      refine ⟨by simp [hsz], by simp; omega, fun u hu => ?_⟩
      rw [getD_modify, List.filter_append, List.filter_cons, List.filter_nil]
      by_cases hug : u = F.gid.getD v 0
      · have hget_u := hget u hu
        rw [hug] at hget_u ⊢
        simp only [hsz, hgv_lt, and_self, ↓reduceIte, Array.toList_push, decide_true,
          hget_u, List.append_assoc]
      · have hne : F.gid.getD v 0 ≠ u := Ne.symm hug
        simp only [hug, false_and, ↓reduceIte, hne, decide_false, Bool.false_eq_true, List.append_nil]
        exact hget u hu)
  obtain ⟨inL3, c3, h3_eq⟩ : ∃ x y, (forL region.toList inL0 bodyInL).run c2 = (x, y) := ⟨_, _, rfl⟩
  rw [h3_eq] at h3; dsimp only at h3
  obtain ⟨hinL3_sz, hc3, hinL3_get⟩ := h3
  -- Bound `region.toList.length ≤ m_a` and `(region.toList.map upF.size).sum ≤ e_a`
  let Rfin : Finset (Fin F.M) :=
    (region.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin F.M)) (fun x hx => ((hreg_iff x).mp hx).1)).toFinset
  have hRsub : Rfin ⊆ agentNodes F a := by
    intro u hu; simp only [Rfin, List.mem_toFinset, List.mem_pmap] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hreg_iff x).mp hx).2.1⟩
  have hRndp : (region.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin F.M)) (fun x hx => ((hreg_iff x).mp hx).1)).Nodup :=
    List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hreg_nd
  have hreg_len_le : region.toList.length ≤ m_a := by
    have hc := Finset.card_le_card hRsub
    rw [List.toFinset_card_of_nodup hRndp, List.length_pmap, hA_card] at hc; exact hc
  have hreg_sum_le : (region.toList.map fun v => (F.upF.getD v #[]).size).sum ≤ e_a := by
    have hsum_eq : (region.toList.map fun v => (F.upF.getD v #[]).size).sum =
        ∑ u ∈ Rfin, (F.upF.getD u.val #[]).size := by
      rw [List.sum_toFinset _ hRndp]
      congr 1
      rw [List.map_pmap]
      simp
    rw [hsum_eq, ← hA_sum]
    exact Finset.sum_le_sum_of_subset hRsub
  have hol : outs0.toList.length = outs0.size := Array.length_toList
  rw [h1_eq]; dsimp only
  rw [h2_eq]; dsimp only
  rw [h3_eq]; dsimp only
  refine ⟨hcnt2_sz, hinL3_sz, by omega, hcnt2_oth, ?_, ?_⟩
  · intro v hv hvo _
    rw [hcnt2_get v hv hvo]
    congr 2
    apply List.filter_congr
    intro u hu
    have ⟨hu_lt, hu_own⟩ := hF.dnF_lt_own hv hu
    have hown_a : F.own.getD u 0 = a.val := hu_own.trans hvo
    by_cases hir : inReg.getD u false = true
    · simp [hir, hreg_iff u, hu_lt, hown_a]
    · have hirf : inReg.getD u false = false := Bool.eq_false_iff.mpr hir
      simp [hirf, hreg_iff u]
  · intro u hu
    refine ⟨region.toList.filter (fun v => decide (F.gid.getD v 0 = u)), hinL3_get u hu,
      List.Nodup.filter _ hreg_nd, fun v => ?_⟩
    simp only [List.mem_filter, decide_eq_true_eq, hreg_iff v]; tauto

private lemma hmInitAgent_spec_aux
    (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
    (X : Equiv.Perm (Fin n)) (F : Flat) (fuel : ℕ)
    (pos mem mark : Array ℕ) (vis : Array Bool) (S : HMSt) (a : Fin n) (c : ℕ)
    (hI : Represents I H) (hI' : Represents I' H') (hcore : H.IsCore X) (himp : IsPImprovement p H H')
    (hF : ValidFlat H I F)
    (hfuel : F.M < fuel)
    (hpos_sz : pos.size = n) (hmem_sz : mem.size = n) (hmark_sz : mark.size = n) (hvis_sz : vis.size = F.M)
    (hinQ_sz : S.inQ.size = n) (hrootN_sz : S.rootN.size = n) (hvroot_sz : S.vroot.size = n)
    (hir_sz : S.inReg.size = F.M) (hcnt_sz : S.cnt.size = F.M) (hinL_sz : S.inL.size = n)
    (hmem_le : ∀ b < n, mem.getD b 0 ≤ a.val)
    (hmark_le : ∀ b < n, mark.getD b 0 ≤ a.val)
    (hvis_a : ∀ v < F.M, F.own.getD v 0 = a.val → vis.getD v false = false)
    (hir_a : ∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = false)
    (hcnt_a : ∀ v < F.M, F.own.getD v 0 = a.val → S.cnt.getD v 0 = 0) :
    let res := (hmInitAgent I I' X p F fuel pos mem mark vis S a).run c
    let pos' := res.1.1
    let mem' := res.1.2.1
    let mark' := res.1.2.2.1
    let vis' := res.1.2.2.2.1
    let S' := res.1.2.2.2.2
    let m_a := (I.verts a).length
    let e_a := ((I.verts a).map fun b => (I.up a b).length).sum
    let useP : Prop := a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
    res.2 ≤ c + 60 * (m_a + e_a) ∧
    pos'.size = n ∧ mem'.size = n ∧ mark'.size = n ∧ vis'.size = F.M ∧
    S'.inQ.size = n ∧ S'.rootN.size = n ∧ S'.vroot.size = n ∧
    S'.inReg.size = F.M ∧ S'.cnt.size = F.M ∧ S'.inL.size = n ∧
    S'.Y = S.Y ∧ S'.Yin = S.Yin ∧ S'.R = S.R ∧ S'.inP = S.inP ∧
    S'.active = S.active ∧ S'.blocked = S.blocked ∧
    (∀ b < n, mem'.getD b 0 ≤ a.val + 1) ∧
    (∀ b < n, mark'.getD b 0 ≤ a.val + 1) ∧
    (∀ v < F.M, F.own.getD v 0 ≠ a.val →
      vis'.getD v false = vis.getD v false ∧
      S'.inReg.getD v false = S.inReg.getD v false ∧
      S'.cnt.getD v 0 = S.cnt.getD v 0) ∧
    (∀ b < n, b ≠ a.val →
      S'.inQ.getD b false = S.inQ.getD b false ∧
      S'.rootN.getD b none = S.rootN.getD b none ∧
      S'.vroot.getD b #[] = S.vroot.getD b #[]) ∧
    (S'.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
    (useP → S'.rootN.getD a.val none = none ∧ (S'.vroot.getD a.val #[]).toList.Nodup ∧
      ∀ v, v ∈ (S'.vroot.getD a.val #[]).toList ↔
        ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
          ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p) ∧
    (¬ useP → ∃ x0 < F.M, S'.rootN.getD a.val none = some x0 ∧
      F.own.getD x0 0 = a.val ∧ F.gid.getD x0 0 = (X a).val ∧
      S'.vroot.getD a.val #[] = #[]) ∧
    (∀ v < F.M, F.own.getD v 0 = a.val →
      ∀ b : Fin n, F.gid.getD v 0 = b.val →
        (S'.inReg.getD v false = true ↔ (useP ∧ H'.lt a p b) ∨ (¬ useP ∧ H'.lt a (X a) b))) ∧
    (∀ v < F.M, F.own.getD v 0 = a.val → S'.inReg.getD v false = true →
      let outs0 := match S'.rootN.getD a.val none with
        | none => S'.vroot.getD a.val #[]
        | some x0 => F.upF.getD x0 #[]
      S'.cnt.getD v 0 =
        (if v ∈ outs0.toList then 1 else 0) +
        ((F.dnF.getD v #[]).toList.filter (fun u => S'.inReg.getD u false)).length) ∧
    (∀ u < n, ∃ added : List ℕ,
      (S'.inL.getD u #[]).toList = (S.inL.getD u #[]).toList ++ added ∧
      added.Nodup ∧
      ∀ v, v ∈ added ↔
        v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = u ∧ S'.inReg.getD v false = true) := by
  set o := F.off.getD a.val 0
  set stamp := a.val + 1
  set m_a := (I.verts a).length
  set e_a := ((I.verts a).map fun b => (I.up a b).length).sum
  have hm_pos : 1 ≤ m_a := List.length_pos_of_mem (((hI a).2.1 a).mpr ((H.isStrictOrder a).irrefl a))
  -- Phase 1: `pos, mem`
  have hp1 := phase1_pos_mem hI a (c + 1) pos mem hpos_sz hmem_sz hmem_le
  dsimp only at hp1
  obtain ⟨⟨pos1, mem1, i1⟩, c1, hp1_eq⟩ : ∃ x y,
      (forL (I.verts a) (pos, mem, 0) (initPosMemBody stamp)).run (c + 1) = (x, y) := ⟨⟨_, _, _⟩, _, rfl⟩
  rw [hp1_eq] at hp1; dsimp only at hp1
  obtain ⟨hpos1_sz, hmem1_sz, hc1, hmem1_le, hmem1_iff, hpos1_spec⟩ := hp1
  -- Phase 2a: `foundP`
  have hp2a := phase2_foundP (I'.verts a) p (c1 + 1)
  dsimp only at hp2a
  obtain ⟨foundP, c2a, hp2a_eq⟩ : ∃ x y,
      (forL (I'.verts a) false fun f b => opn 1 (f || decide (b = p))).run (c1 + 1) = (x, y) := ⟨_, _, rfl⟩
  rw [hp2a_eq] at hp2a; dsimp only at hp2a
  obtain ⟨hfoundP, hc2a⟩ := hp2a
  have hverts'_le := imp_verts_len_le hI hI' himp a
  -- Phase 2b: `viaP`
  set upP := if foundP then I'.up a p else []
  set dnP := if foundP then I'.down a p else []
  have hp2b := phase2_viaP hI hI' hF himp a pos1 mem1 (c2a + 2) hmem1_iff hpos1_spec
  let viaPBody := fun (acc : Array ℕ) (b : Fin n) => do
    match ← hmNodeOf o stamp mem1 pos1 b.val with
    | some v => push acc v
    | none => opn 1 acc
  obtain ⟨viaP, c2b, hp2b_eq⟩ : ∃ x y, (forL upP #[] viaPBody).run (c2a + 2) = (x, y) := ⟨_, _, rfl⟩
  have hp2b' : viaP.toList.Nodup ∧ viaP.size ≤ m_a ∧ c2b ≤ (c2a + 2) + 5 * m_a ∧
      ∀ v, v ∈ viaP.toList ↔
        ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
          ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p := by
    dsimp only at hp2b; rw [← hfoundP] at hp2b; change _ at hp2b; rw [hp2b_eq] at hp2b; exact hp2b
  obtain ⟨hviaP_nd, hviaP_sz, hc2b, hviaP_iff⟩ := hp2b'
  -- Phase 2c: `xnode`
  have hxa_in : X a ∈ I.verts a := ((hI a).2.1 (X a)).mpr (hcore.1 a)
  obtain ⟨jx, hjx, hxj⟩ := List.getElem_of_mem hxa_in
  have ⟨hpos_x, hmem_x⟩ := hpos1_spec jx hjx
  rw [hxj] at hpos_x hmem_x
  set x0 := o + jx
  have ⟨hx0_lt, hx0_own, hx0_gid⟩ := hF.node_spec a jx hjx
  rw [hxj] at hx0_gid
  have hxnode_run : (hmNodeOf o stamp mem1 pos1 (X a).val).run c2b = (some x0, c2b + 3) := by
    simp only [hmNodeOf, stamp, run_bind, run_rd, hmem_x, ↓reduceIte, hpos_x, run_opn, x0]
  -- Phase 3: `q, mark, vis`
  let qProg : Prog (Bool × Array ℕ × Array Bool) := do
    if decide (a = p) ∨ decide (X a = p) then opn 2 (false, mark, vis)
    else
      let mark ← forL dnP mark fun mark c => wr mark c.val stamp
      let vis ← wr vis x0 true
      let (_, vis, hit) ← whileF fuel (#[x0], vis, false) (hmDFSBody F mark stamp)
      pure (hit, mark, vis)
  obtain ⟨⟨q, mark1, vis1⟩, c3, hq_eq⟩ : ∃ x y, qProg.run (c2b + 3) = (x, y) := ⟨⟨_, _, _⟩, _, rfl⟩
  have hq_spec : mark1.size = n ∧ vis1.size = F.M ∧
      c3 ≤ (c2b + 3) + 3 + 8 * m_a + 4 * e_a ∧
      (∀ b < n, mark1.getD b 0 ≤ stamp) ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val → vis1.getD v false = vis.getD v false) ∧
      (q = true ↔ a ∈ Qset H' X p) := by
    by_cases htriv : a = p ∨ X a = p
    · have hcond : (decide (a = p) ∨ decide (X a = p)) = true := by
        rcases htriv with h | h <;> simp [h]
      have hrun : qProg.run (c2b + 3) = ((false, mark, vis), c2b + 5) := by
        simp only [qProg, hcond, ↓reduceIte, run_opn]
      rw [hq_eq] at hrun
      obtain ⟨h1, h2⟩ := Prod.mk.inj hrun
      obtain ⟨rq, rmk, rvis⟩ : false = q ∧ mark = mark1 ∧ vis = vis1 := by
        cases h1; exact ⟨rfl, rfl, rfl⟩
      subst rq; subst rmk; subst rvis
      refine ⟨hmark_sz, hvis_sz, by omega, fun b hb => Nat.le_succ_of_le (hmark_le b hb),
        fun _ _ _ => rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, Qset, Set.mem_setOf_eq, not_and]
      intro hap hlt
      rcases htriv with h | h
      · exact hap h
      · rw [h] at hlt; exact (H'.isStrictOrder a).irrefl p hlt
    · push Not at htriv
      have ⟨hap, hxap⟩ := htriv
      have hcond : ¬ (decide (a = p) = true ∨ decide (X a = p) = true) := by simp [hap, hxap]
      have hmk := phase3_mark_dnP hI hI' himp a mark (c2b + 3) hmark_sz hmark_le
      dsimp only at hmk
      obtain ⟨mk1, cmk, hmk_eq⟩ : ∃ x y,
          (forL dnP mark fun mark c => wr mark c.val stamp).run (c2b + 3) = (x, y) := ⟨_, _, rfl⟩
      rw [← hfoundP] at hmk; change _ at hmk; rw [hmk_eq] at hmk; dsimp only at hmk
      obtain ⟨hmk_sz, hcmk, hmk_le, hmk_iff⟩ := hmk
      have hdfs := phase3_q_dfs hI hF a fuel (cmk + 1) stamp hfuel mk1 vis x0 hx0_lt hx0_own hvis_sz hvis_a
      dsimp only at hdfs
      obtain ⟨⟨_, v1, hit1⟩, cdfs, hdfs_eq⟩ : ∃ x y,
          (whileF fuel (#[x0], vis.setIfInBounds x0 true, false) (hmDFSBody F mk1 stamp)).run (cmk + 1) = (x, y) := ⟨⟨_, _, _⟩, _, rfl⟩
      rw [hdfs_eq] at hdfs; dsimp only at hdfs
      obtain ⟨hv1_sz, hv1_oth, hcdfs, hhit_iff⟩ := hdfs
      have hrun : qProg.run (c2b + 3) = ((hit1, mk1, v1), cdfs) := by
        simp only [qProg, hcond, ↓reduceIte, run_bind, hmk_eq, run_wr, hdfs_eq, run_pure]
      rw [hq_eq] at hrun
      obtain ⟨h1, h2⟩ := Prod.mk.inj hrun
      cases h1; subst h2
      refine ⟨hmk_sz, hv1_sz, by omega, hmk_le, hv1_oth, ?_⟩
      rw [hhit_iff, Qset, Set.mem_setOf_eq, q_char hI' hcore himp hap hxap]
      constructor
      · rintro ⟨v, hv_lt, hv_own, hrt, hmk_v⟩
        refine ⟨hap, ⟨F.gid.getD v 0, hF.gid_lt hv_lt⟩, (hmk_iff _).mp hmk_v, ?_⟩
        rcases (reach_H_iff hI hF a x0 v hx0_lt hv_lt hx0_own hv_own).mp hrt with rfl | hlt
        · exact Or.inl (Fin.ext hx0_gid.symm)
        · have hx0_eq : (⟨F.gid.getD x0 0, hF.gid_lt hx0_lt⟩ : Fin n) = X a := Fin.ext hx0_gid
          exact Or.inr (hx0_eq ▸ hlt)
      · rintro ⟨_, d, hd_dn, hxd⟩
        have hd_in : d ∈ I.verts a := (imp_down_p_sub hI hI' himp a d hd_dn).2
        obtain ⟨jd, hjd, hdj⟩ := List.getElem_of_mem hd_in
        set vd := o + jd
        have ⟨hvd_lt, hvd_own, hvd_gid⟩ := hF.node_spec a jd hjd
        rw [hdj] at hvd_gid
        refine ⟨vd, hvd_lt, hvd_own, ?_, by rw [hvd_gid]; exact (hmk_iff d).mpr hd_dn⟩
        rw [reach_H_iff hI hF a x0 vd hx0_lt hvd_lt hx0_own hvd_own]
        rcases hxd with rfl | hlt
        · left
          have hjeq : jx = jd := (List.Nodup.getElem_inj_iff (hI a).1).mp (hxj.trans hdj.symm)
          rw [show x0 = o + jx from rfl, show vd = o + jd from rfl, hjeq]
        · right
          have h1 : (⟨F.gid.getD x0 0, hF.gid_lt hx0_lt⟩ : Fin n) = X a := Fin.ext hx0_gid
          have h2 : (⟨F.gid.getD vd 0, hF.gid_lt hvd_lt⟩ : Fin n) = d := Fin.ext hvd_gid
          rw [h1, h2]; exact hlt
  obtain ⟨hmark1_sz, hvis1_sz, hc3, hmark1_le, hvis1_oth, hq_iff⟩ := hq_spec
  -- Phase 4: `useP`, `inQ`, `rootN`, `vroot`, `outs0`, `inReg`, `region`
  let usePb := q || decide (X a = p ∧ a ≠ p)
  have huseP_iff : usePb = true ↔ (a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)) := by
    simp only [usePb, Bool.or_eq_true, hq_iff, decide_eq_true_eq]
  let outs0 := if usePb then viaP else F.upF.getD x0 #[]
  have houts0_nd : outs0.toList.Nodup := by
    simp only [outs0]
    split_ifs
    · exact hviaP_nd
    · exact hF.upF_nodup x0 hx0_lt
  have houts0_own : ∀ w ∈ outs0.toList, w < F.M ∧ F.own.getD w 0 = a.val := by
    simp only [outs0]; split_ifs
    · intro w hw; obtain ⟨h1, h2, _⟩ := (hviaP_iff w).mp hw; exact ⟨h1, h2⟩
    · intro w hw; exact ⟨(hF.upF_lt_own hx0_lt hw).1, (hF.upF_lt_own hx0_lt hw).2.trans hx0_own⟩
  have houts0_sz : outs0.size ≤ m_a := by
    simp only [outs0]; split_ifs
    · exact hviaP_sz
    · rw [show x0 = F.off.getD a.val 0 + jx from rfl, hF.upF_len_eq hI a jx hjx]
      have hsub : (I.up a (I.verts a)[jx]).toFinset ⊆ (I.verts a).toFinset := fun b hb => by
        rw [List.mem_toFinset] at hb ⊢
        have ⟨hacc, hlt, _⟩ := ((hI a).2.2.1 _ b).mp hb
        exact ((hI a).2.1 b).mpr fun hba => hacc ((H.isStrictOrder a).trans _ b a hlt hba)
      have hc := Finset.card_le_card hsub
      rwa [List.toFinset_card_of_nodup ((hI a).2.2.2.2.1 _), List.toFinset_card_of_nodup (hI a).1] at hc
  have hp4 := phase4_region_dfs hI hF a fuel (c3 + 4) hfuel S.inReg outs0 hir_sz hir_a houts0_own houts0_sz
  dsimp only at hp4
  obtain ⟨⟨inReg_mid, stk_mid⟩, c4a, hp4a_eq⟩ : ∃ x y,
      (forL outs0.toList (S.inReg, #[]) hmRegInnerBody).run (c3 + 4) = (x, y) := ⟨⟨_, _⟩, _, rfl⟩
  obtain ⟨⟨_, inReg1, region⟩, c4, hp4b_eq⟩ : ∃ x y,
      (whileF fuel (stk_mid, inReg_mid, #[]) (hmRegBody F)).run c4a = (x, y) := ⟨⟨_, _, _⟩, _, rfl⟩
  rw [hp4a_eq] at hp4; dsimp only at hp4; rw [hp4b_eq] at hp4; dsimp only at hp4
  obtain ⟨hir1_sz, hc4, hreg_nd, hreg_sz, hir1_oth, hreg_iff, hir1_iff⟩ := hp4
  -- Phase 5: `cnt`, `inL`
  have hp5 := phase5_cnt_inL hI hF a outs0 region inReg1 S.cnt S.inL c4
    houts0_nd houts0_own houts0_sz hreg_nd hreg_iff hcnt_sz hcnt_a hinL_sz
  dsimp only at hp5
  obtain ⟨cnt_mid, c5a, hp5a_eq⟩ : ∃ x y, (forL outs0.toList S.cnt hmIncr).run c4 = (x, y) := ⟨_, _, rfl⟩
  let bodyCnt := fun (cnt : Array ℕ) (v : ℕ) => do
    let outs ← rd F.upF v #[]
    forL outs.toList cnt hmIncr
  obtain ⟨cnt1, c5b, hp5b_eq⟩ : ∃ x y, (forL region.toList cnt_mid bodyCnt).run c5a = (x, y) := ⟨_, _, rfl⟩
  let bodyInL := fun (inL : Array (Array ℕ)) (v : ℕ) => do
    let h ← rd F.gid v 0
    pushAt inL h v
  obtain ⟨inL1, c5, hp5c_eq⟩ : ∃ x y, (forL region.toList S.inL bodyInL).run c5b = (x, y) := ⟨_, _, rfl⟩
  rw [hp5a_eq] at hp5; dsimp only at hp5; rw [hp5b_eq] at hp5; dsimp only at hp5; rw [hp5c_eq] at hp5; dsimp only at hp5
  obtain ⟨hcnt1_sz, hinL1_sz, hc5, hcnt1_oth, hcnt1_spec, hinL1_spec⟩ := hp5
  -- Connect `(hmInitAgent ...).run c` to our phase outputs!
  have hfull : (hmInitAgent I I' X p F fuel pos mem mark vis S a).run c =
      ((pos1, mem1, mark1, vis1,
        { S with inQ := S.inQ.setIfInBounds a.val q,
                 rootN := S.rootN.setIfInBounds a.val (if usePb then none else some x0),
                 vroot := S.vroot.setIfInBounds a.val (if usePb then viaP else #[]),
                 inReg := inReg1, cnt := cnt1, inL := inL1 }), c5) := by
    have houts_run : (if usePb then opn 1 viaP else rd F.upF x0 #[]).run (c3 + 3) = (outs0, c3 + 4) := by
      simp only [outs0]; split_ifs <;> simp only [run_opn, run_rd]
    have h2 : c2a + 1 + 1 = c2a + 2 := by omega
    have h3 : c3 + 1 + 1 + 1 = c3 + 3 := by omega
    rw [hmInitAgent, run_bind, run_rd]; dsimp only
    rw [run_bind]
    have hp1' : (forL (I.verts a) (pos, mem, 0) fun x b => do
        let pos ← wr x.1 b.val x.2.2
        let mem ← wr x.2.1 b.val (a.val + 1)
        opn 1 (pos, mem, x.2.2 + 1)).run (c + 1) = ((pos1, mem1, i1), c1) := hp1_eq
    rw [hp1']; dsimp only
    rw [run_bind, run_opn]; dsimp only
    rw [run_bind, hp2a_eq]; dsimp only
    rw [run_bind, run_opn]; dsimp only
    rw [run_bind, run_opn]; dsimp only
    rw [h2, run_bind]
    have hp2b' : (forL (if foundP = true then I'.up a p else []) #[] fun acc b => do
        match ← (do
          let m ← rd mem1 b.val 0
          if m = a.val + 1 then do let j ← rd pos1 b.val 0; opn 1 (some (F.off.getD a.val 0 + j)) else opn 1 none) with
        | some v => push acc v
        | none => opn 1 acc).run (c2a + 2) = (viaP, c2b) := hp2b_eq
    erw [hp2b']; dsimp only
    rw [run_bind]
    have hxnode' : (do
        let m ← rd mem1 (X a).val 0
        if m = a.val + 1 then do let j ← rd pos1 (X a).val 0; opn 1 (some (F.off.getD a.val 0 + j))
        else opn 1 none).run c2b = (some x0, c2b + 3) := hxnode_run
    erw [hxnode']; dsimp only
    have hq_cont : ∀ {β : Type} (k : Bool × Array ℕ × Array Bool → Prog β),
        (if decide (a = p) = true ∨ decide (X a = p) = true then opn 2 (false, mark, vis) >>= k
        else (do
          let mark ← forL (if foundP = true then I'.down a p else []) mark fun mark c => wr mark c.val (a.val + 1)
          let vis ← wr vis x0 true
          let (_, vis, hit) ← whileF fuel (#[x0], vis, false) (hmDFSBody F mark (a.val + 1))
          k (hit, mark, vis))).run (c2b + 3) = (k (q, mark1, vis1)).run c3 := by
      intro β k
      have heq : (if decide (a = p) = true ∨ decide (X a = p) = true then opn 2 (false, mark, vis) >>= k
        else (do
          let mark ← forL (if foundP = true then I'.down a p else []) mark fun mark c => wr mark c.val (a.val + 1)
          let vis ← wr vis x0 true
          let (_, vis, hit) ← whileF fuel (#[x0], vis, false) (hmDFSBody F mark (a.val + 1))
          k (hit, mark, vis))).run (c2b + 3) = (qProg >>= k).run (c2b + 3) := by
        dsimp only [qProg, dnP, stamp]; split_ifs <;> rfl
      rw [heq, run_bind, hq_eq]
    erw [hq_cont]; dsimp only
    rw [run_bind, run_wr]; dsimp only
    rw [run_bind, run_wr]; dsimp only
    rw [run_bind, run_wr]; dsimp only
    rw [h3]
    have houts_cont : ∀ {β : Type} (k : Array ℕ → Prog β),
        (if usePb = true then opn 1 viaP >>= k else rd F.upF x0 #[] >>= k).run (c3 + 3) =
        (k outs0).run (c3 + 4) := by
      intro β k
      have heq : (if usePb = true then opn 1 viaP >>= k else rd F.upF x0 #[] >>= k).run (c3 + 3) =
          ((if usePb = true then opn 1 viaP else rd F.upF x0 #[]) >>= k).run (c3 + 3) := by
        split_ifs <;> rfl
      rw [heq, run_bind, houts_run]
    erw [houts_cont]
    rw [run_bind]; erw [hp4a_eq]; dsimp only
    rw [run_bind]; erw [hp4b_eq]; dsimp only
    rw [run_bind]; erw [hp5a_eq]; dsimp only
    rw [run_bind]; erw [hp5b_eq]; dsimp only
    rw [run_bind]; erw [hp5c_eq]
    rw [run_pure]
  rw [hfull]; dsimp only
  refine ⟨by omega, hpos1_sz, hmem1_sz, hmark1_sz, hvis1_sz,
    by simp [hinQ_sz], by simp [hrootN_sz], by simp [hvroot_sz], hir1_sz, hcnt1_sz, hinL1_sz,
    rfl, rfl, rfl, rfl, rfl, rfl, hmem1_le, hmark1_le,
    fun v hv hvo => ⟨hvis1_oth v hv hvo, hir1_oth v hv hvo, hcnt1_oth v hv hvo⟩,
    fun b hb hba => by
      rw [getD_setIfInBounds, getD_setIfInBounds, getD_setIfInBounds]
      simp [hba],
    by rw [getD_setIfInBounds]; simp [hinQ_sz, a.isLt, hq_iff],
    ?_, ?_, ?_, ?_, hinL1_spec⟩
  · intro huse
    have hub : usePb = true := huseP_iff.mpr huse
    rw [getD_setIfInBounds, getD_setIfInBounds]
    simp only [hrootN_sz, hvroot_sz, a.isLt, and_self, ↓reduceIte, hub]
    exact ⟨trivial, hviaP_nd, hviaP_iff⟩
  · intro hnot
    have hub : usePb = false := Bool.eq_false_iff.mpr fun h => hnot (huseP_iff.mp h)
    rw [getD_setIfInBounds, getD_setIfInBounds]
    simp only [hrootN_sz, hvroot_sz, a.isLt, and_self, ↓reduceIte, hub, Bool.false_eq_true]
    exact ⟨x0, hx0_lt, rfl, hx0_own, hx0_gid, trivial⟩
  · intro v hv hvo b hgb
    rw [hir1_iff v hv hvo]
    by_cases huse : a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
    · have hub : usePb = true := huseP_iff.mpr huse
      simp only [outs0, hub, ↓reduceIte, huse, true_and, not_true_eq_false, false_and, or_false]
      rw [(region_char_useP hI' hcore himp huse).2]
      constructor
      · rintro ⟨w, hw, hrt⟩
        obtain ⟨hw_lt, hw_own, hwg_lt, hwg_up⟩ := (hviaP_iff w).mp hw
        refine ⟨⟨F.gid.getD w 0, hwg_lt⟩, hwg_up, ?_⟩
        rcases (reach_H_iff hI hF a w v hw_lt hv hw_own hvo).mp hrt with rfl | hlt
        · exact Or.inl (Fin.ext hgb)
        · have hb_eq : (⟨F.gid.getD v 0, hF.gid_lt hv⟩ : Fin n) = b := Fin.ext hgb
          exact Or.inr (hb_eq ▸ hlt)
      · rintro ⟨c', hc'_up, hcb⟩
        have hc'_in : c' ∈ I.verts a := (imp_up_p_sub hI hI' himp a c' hc'_up).2
        obtain ⟨jc, hjc, hcj⟩ := List.getElem_of_mem hc'_in
        set wc := o + jc
        have ⟨hwc_lt, hwc_own, hwc_gid⟩ := hF.node_spec a jc hjc
        rw [hcj] at hwc_gid
        refine ⟨wc, (hviaP_iff wc).mpr ⟨hwc_lt, hwc_own, by rw [hwc_gid]; exact c'.isLt, ?_⟩, ?_⟩
        · have hce : (⟨F.gid.getD wc 0, by rw [hwc_gid]; exact c'.isLt⟩ : Fin n) = c' := Fin.ext hwc_gid
          rw [hce]; exact hc'_up
        · rw [reach_H_iff hI hF a wc v hwc_lt hv hwc_own hvo]
          rcases hcb with rfl | hlt
          · left
            obtain ⟨jv, hjv, hv_eq⟩ := hF.node_of_own hv hvo
            have hgv : (I.verts a)[jv] = c' := Fin.ext ((hF.node_spec a jv hjv).2.2.symm.trans (hv_eq ▸ hgb))
            have hjeq : jc = jv := (List.Nodup.getElem_inj_iff (hI a).1).mp (hcj.trans hgv.symm)
            rw [hv_eq]; dsimp only [wc, o]; rw [hjeq]
          · right
            have h1 : (⟨F.gid.getD wc 0, hF.gid_lt hwc_lt⟩ : Fin n) = c' := Fin.ext hwc_gid
            have h2 : (⟨F.gid.getD v 0, hF.gid_lt hv⟩ : Fin n) = b := Fin.ext hgb
            rw [h1, h2]; exact hlt
    · have hub : usePb = false := Bool.eq_false_iff.mpr fun h => huse (huseP_iff.mp h)
      simp only [outs0, hub, ↓reduceIte, Bool.false_eq_true, huse, false_and, not_false_eq_true, true_and, false_or]
      rw [region_char_not_useP himp huse]
      constructor
      · rintro ⟨w, hw, hrt⟩
        have ⟨hw_lt, hw_own'⟩ := hF.upF_lt_own hx0_lt hw
        have hw_own : F.own.getD w 0 = a.val := hw_own'.trans hx0_own
        obtain ⟨jw, hjw, hw_eq, hup⟩ := (hF.upF_mem a jx hjx w).mp hw
        have hx_w : H.lt a (X a) ⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩ := by
          have hgw : (⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩ : Fin n) = (I.verts a)[jw] :=
            Fin.ext (show F.gid.getD w 0 = ((I.verts a)[jw]).val by rw [hw_eq]; exact (hF.node_spec a jw hjw).2.2)
          rw [← hxj, hgw]; exact (((hI a).2.2.1 _ _).mp hup).2.1
        rcases (reach_H_iff hI hF a w v hw_lt hv hw_own hvo).mp hrt with rfl | hlt
        · have hb_eq : (⟨F.gid.getD w 0, hF.gid_lt hw_lt⟩ : Fin n) = b := Fin.ext hgb
          exact hb_eq ▸ hx_w
        · have hb_eq : (⟨F.gid.getD v 0, hF.gid_lt hv⟩ : Fin n) = b := Fin.ext hgb
          exact (H.isStrictOrder a).trans _ _ _ hx_w (hb_eq ▸ hlt)
      · intro hxb
        obtain ⟨d, hd_up, hdb⟩ := exists_cover_up hI a (X a) b (hcore.1 a) hxb
        have hxd : H.lt a (X a) d := (((hI a).2.2.1 (X a) d).mp hd_up).2.1
        have hd_acc : H.Acceptable a d := fun hda => hcore.1 a ((H.isStrictOrder a).trans (X a) d a hxd hda)
        obtain ⟨jd, hjd, hdj⟩ := List.getElem_of_mem (((hI a).2.1 d).mpr hd_acc)
        set wd := o + jd
        have ⟨hwd_lt, hwd_own, hwd_gid⟩ := hF.node_spec a jd hjd
        rw [hdj] at hwd_gid
        have hwd_up : wd ∈ (F.upF.getD x0 #[]).toList := by
          rw [show x0 = F.off.getD a.val 0 + jx from rfl, hF.upF_mem a jx hjx wd]
          exact ⟨jd, hjd, rfl, by rw [hxj, hdj]; exact hd_up⟩
        refine ⟨wd, hwd_up, ?_⟩
        rw [reach_H_iff hI hF a wd v hwd_lt hv hwd_own hvo]
        rcases hdb with rfl | hlt
        · left
          obtain ⟨jv, hjv, hv_eq⟩ := hF.node_of_own hv hvo
          have hgv : (I.verts a)[jv] = d := Fin.ext ((hF.node_spec a jv hjv).2.2.symm.trans (hv_eq ▸ hgb))
          have hjeq : jd = jv := (List.Nodup.getElem_inj_iff (hI a).1).mp (hdj.trans hgv.symm)
          rw [hv_eq]; dsimp only [wd, o]; rw [hjeq]
        · right
          have h1 : (⟨F.gid.getD wd 0, hF.gid_lt hwd_lt⟩ : Fin n) = d := Fin.ext hwd_gid
          have h2 : (⟨F.gid.getD v 0, hF.gid_lt hv⟩ : Fin n) = b := Fin.ext hgb
          rw [h1, h2]; exact hlt
  · intro v hv hvo hirv
    have houts_eq : (match (S.rootN.setIfInBounds a.val (if usePb then none else some x0)).getD a.val none with
        | none => (S.vroot.setIfInBounds a.val (if usePb then viaP else #[])).getD a.val #[]
        | some x0 => F.upF.getD x0 #[]) = outs0 := by
      rw [getD_setIfInBounds, getD_setIfInBounds]
      simp only [hrootN_sz, hvroot_sz, a.isLt, and_self, ↓reduceIte, outs0]
      cases usePb <;> rfl
    rw [houts_eq]
    exact hcnt1_spec v hv hvo hirv

end HMInitAgentProof

theorem solution :
    ∀ (n : ℕ) (H H' : Market (Fin n)) (I I' : HassePres n) (p : Fin n)
      (X : Equiv.Perm (Fin n)) (fuel : ℕ)
      (pos mem mark : Array ℕ) (vis : Array Bool) (S : HMSt) (a : Fin n) (c : ℕ),
      Represents I H → Represents I' H' → H.IsCore X → IsPImprovement p H H' →
      let F := ((preprocess I).run 0).1
      F.M < fuel →
      pos.size = n → mem.size = n → mark.size = n → vis.size = F.M →
      S.inQ.size = n → S.rootN.size = n → S.vroot.size = n →
      S.inReg.size = F.M → S.cnt.size = F.M → S.inL.size = n →
      (∀ b < n, mem.getD b 0 ≤ a.val) →
      (∀ b < n, mark.getD b 0 ≤ a.val) →
      (∀ v < F.M, F.own.getD v 0 = a.val → vis.getD v false = false) →
      (∀ v < F.M, F.own.getD v 0 = a.val → S.inReg.getD v false = false) →
      (∀ v < F.M, F.own.getD v 0 = a.val → S.cnt.getD v 0 = 0) →
      let res := (hmInitAgent I I' X p F fuel pos mem mark vis S a).run c
      let pos' := res.1.1
      let mem' := res.1.2.1
      let mark' := res.1.2.2.1
      let vis' := res.1.2.2.2.1
      let S' := res.1.2.2.2.2
      let m_a := (I.verts a).length
      let e_a := ((I.verts a).map fun b => (I.up a b).length).sum
      let useP : Prop := a ∈ Qset H' X p ∨ (X a = p ∧ a ≠ p)
      res.2 ≤ c + 60 * (m_a + e_a) ∧
      pos'.size = n ∧ mem'.size = n ∧ mark'.size = n ∧ vis'.size = F.M ∧
      S'.inQ.size = n ∧ S'.rootN.size = n ∧ S'.vroot.size = n ∧
      S'.inReg.size = F.M ∧ S'.cnt.size = F.M ∧ S'.inL.size = n ∧
      S'.Y = S.Y ∧ S'.Yin = S.Yin ∧ S'.R = S.R ∧ S'.inP = S.inP ∧
      S'.active = S.active ∧ S'.blocked = S.blocked ∧
      (∀ b < n, mem'.getD b 0 ≤ a.val + 1) ∧
      (∀ b < n, mark'.getD b 0 ≤ a.val + 1) ∧
      (∀ v < F.M, F.own.getD v 0 ≠ a.val →
        vis'.getD v false = vis.getD v false ∧
        S'.inReg.getD v false = S.inReg.getD v false ∧
        S'.cnt.getD v 0 = S.cnt.getD v 0) ∧
      (∀ b < n, b ≠ a.val →
        S'.inQ.getD b false = S.inQ.getD b false ∧
        S'.rootN.getD b none = S.rootN.getD b none ∧
        S'.vroot.getD b #[] = S.vroot.getD b #[]) ∧
      (S'.inQ.getD a.val false = true ↔ a ∈ Qset H' X p) ∧
      (useP → S'.rootN.getD a.val none = none ∧ (S'.vroot.getD a.val #[]).toList.Nodup ∧
        ∀ v, v ∈ (S'.vroot.getD a.val #[]).toList ↔
          ∃ hv : v < F.M, F.own.getD v 0 = a.val ∧
            ∃ hg : F.gid.getD v 0 < n, ⟨F.gid.getD v 0, hg⟩ ∈ I'.up a p) ∧
      (¬ useP → ∃ x0 < F.M, S'.rootN.getD a.val none = some x0 ∧
        F.own.getD x0 0 = a.val ∧ F.gid.getD x0 0 = (X a).val ∧
        S'.vroot.getD a.val #[] = #[]) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val →
        ∀ b : Fin n, F.gid.getD v 0 = b.val →
          (S'.inReg.getD v false = true ↔ (useP ∧ H'.lt a p b) ∨ (¬ useP ∧ H'.lt a (X a) b))) ∧
      (∀ v < F.M, F.own.getD v 0 = a.val → S'.inReg.getD v false = true →
        let outs0 := match S'.rootN.getD a.val none with
          | none => S'.vroot.getD a.val #[]
          | some x0 => F.upF.getD x0 #[]
        S'.cnt.getD v 0 =
          (if v ∈ outs0.toList then 1 else 0) +
          ((F.dnF.getD v #[]).toList.filter (fun u => S'.inReg.getD u false)).length) ∧
      (∀ u < n, ∃ added : List ℕ,
        (S'.inL.getD u #[]).toList = (S.inL.getD u #[]).toList ++ added ∧
        added.Nodup ∧
        ∀ v, v ∈ added ↔
          v < F.M ∧ F.own.getD v 0 = a.val ∧ F.gid.getD v 0 = u ∧ S'.inReg.getD v false = true) :=
  fun n H H' I I' p X fuel pos mem mark vis S a c hI hI' hcore himp =>
    HMInitAgentProof.hmInitAgent_spec_aux n H H' I I' p X ((preprocess I).run 0).1 fuel
      pos mem mark vis S a c hI hI' hcore himp (HMInitAgentProof.validFlat_of_preprocess hI)

