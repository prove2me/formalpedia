-- Prove2me | solution 1 for HousingImprove.ttc_linear_time
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T17:29:11.621203+00:00
-- url     : https://prove2.me/submissions/1963cb07-6eab-4413-8269-ba98a9fc550e

import Mathlib
import Definitions.hex_4d.hex_f2.Def_HousingImprove_ttcProg
import Theorems.hex_c4.hex_f8.Thm_HousingImprove_preprocess_spec

open HousingImprove

namespace TTCTimeProof

/-! ### Part 1: `Prog` and `Array` helpers -/

lemma run_pure {α : Type} (a : α) (c : ℕ) : (pure a : Prog α).run c = (a, c) := rfl
lemma run_bind {α β : Type} (p : Prog α) (f : α → Prog β) (c : ℕ) :
    (p >>= f).run c = (f (p.run c).1).run (p.run c).2 := rfl
lemma run_tick (k c : ℕ) : (tick k).run c = ((), c + k) := rfl
lemma run_opn {α : Type} (k : ℕ) (a : α) (c : ℕ) : (opn k a).run c = (a, c + k) := rfl
lemma run_alloc {α : Type} (k : ℕ) (v : α) (c : ℕ) :
    (alloc k v).run c = (Array.replicate k v, c + k) := rfl
lemma run_rd {α : Type} (A : Array α) (i : ℕ) (d : α) (c : ℕ) :
    (rd A i d).run c = (A.getD i d, c + 1) := rfl
lemma run_wr {α : Type} (A : Array α) (i : ℕ) (v : α) (c : ℕ) :
    (wr A i v).run c = (A.setIfInBounds i v, c + 1) := rfl
lemma run_pushAt {α : Type} (A : Array (Array α)) (i : ℕ) (v : α) (c : ℕ) :
    (pushAt A i v).run c = (A.modify i (·.push v), c + 1) := rfl
lemma run_push {α : Type} (S : Array α) (v : α) (c : ℕ) :
    (push S v).run c = (S.push v, c + 1) := rfl
lemma run_pop {α : Type} (S : Array α) (c : ℕ) :
    (pop S).run c = ((S.back?, S.pop), c + 1) := rfl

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
    (h0 : P [] l b c)
    (hstep : ∀ pre a suf b c, pre ++ a :: suf = l → P pre (a :: suf) b c →
      P (pre ++ [a]) suf ((f b a).run (c + 1)).1 ((f b a).run (c + 1)).2) :
    P l [] ((forL l b f).run c).1 ((forL l b f).run c).2 :=
  forL_ind_aux l f P hstep l [] b c rfl h0

lemma whileF_ind {σ : Type} (P : ℕ → σ → ℕ → Prop) (Q : σ → ℕ → Prop)
    (body : σ → Prog (Option σ))
    (hstep : ∀ m s c, P m s c →
      match (body s).run (c + 1) with
      | (none, c') => Q s c'
      | (some s', c') => ∃ m', m' < m ∧ P m' s' c') :
    ∀ k m s c, m < k → P m s c →
      Q ((whileF k s body).run c).1 ((whileF k s body).run c).2
  | 0, _, _, _, hm, _ => absurd hm (Nat.not_lt_zero _)
  | k + 1, m, s, c, hm, hP => by
    have h := hstep m s c hP
    have hrun : (whileF (k + 1) s body).run c =
        match (body s).run (c + 1) with
        | (none, c') => (s, c')
        | (some s', c') => (whileF k s' body).run c' := by
      rw [whileF, run_bind, run_tick, run_bind]
      cases (body s).run (c + 1) with
      | mk res c' => cases res <;> rfl
    rw [hrun]
    cases hbody : (body s).run (c + 1) with
    | mk res c' =>
      rw [hbody] at h
      cases res with
      | none => exact h
      | some s' =>
        obtain ⟨m', hm', hP'⟩ := h
        exact whileF_ind P Q body hstep k m' s' c' (by omega) hP'

lemma getD_replicate {α : Type} (k : ℕ) (v d : α) (i : ℕ) :
    (Array.replicate k v).getD i d = if i < k then v else d := by
  simp [Array.getD]

lemma getD_setIfInBounds {α : Type} (A : Array α) (i j : ℕ) (v d : α) :
    (A.setIfInBounds i v).getD j d = if j = i ∧ i < A.size then v else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Ne.symm hji]
  · simp [Array.getD, hi, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt hi)]

lemma getD_modify {α : Type} (A : Array α) (i j : ℕ) (f : α → α) (d : α) :
    (A.modify i f).getD j d = if j = i ∧ i < A.size then f (A.getD i d) else A.getD j d := by
  by_cases hi : i < A.size
  · by_cases hji : j = i
    · subst hji; simp [Array.getD, hi, Array.getElem_modify_self]
    · by_cases hj : j < A.size <;> simp [Array.getD, hi, hj, hji, Array.getElem_modify_of_ne (Ne.symm hji)]
  · by_cases hj : j < A.size
    · have hne : i ≠ j := by omega
      simp [Array.getD, hi, hj, Array.getElem_modify_of_ne hne]
    · simp [Array.getD, hi, hj]

lemma back?_none_iff {α : Type} (A : Array α) : A.back? = none ↔ A.toList = [] := by
  cases A with | mk l => simp [Array.back?]

lemma back?_some_toList {α : Type} (A : Array α) (x : α) (h : A.back? = some x) :
    A.toList = A.pop.toList ++ [x] := by
  have hpos : 0 < A.size := by
    by_contra h0
    have hs : A.size = 0 := by omega
    have hnone : A.back? = none := by simp [Array.back?, hs]
    rw [hnone] at h; cases h
  have hx : A[A.size - 1] = x := by simp [Array.back?, hpos] at h; exact h
  have hpop : A.pop.toList = A.toList.dropLast := by simp [Array.toList_pop]
  rw [hpop, ← hx]
  have hne : A.toList ≠ [] := fun heq => hpos.ne' (by simpa using congrArg List.length heq)
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  congr 1; simp [List.getLast_eq_getElem]

lemma lengthP_run {α : Type} (l : List α) (c : ℕ) :
    (lengthP l).run c = (l.length, c + 2 * l.length) := by
  have h := forL_ind l 0 c (fun k _ => opn 1 (k + 1))
    (fun pre _ k c' => k = pre.length ∧ c' = c + 2 * pre.length)
    ⟨rfl, by simp⟩
    (fun pre a suf k c1 _ ⟨hk, hc1⟩ => by
      simp only [run_opn, List.length_append, List.length_singleton]
      exact ⟨by omega, by omega⟩)
  exact Prod.ext h.1 h.2

/-! ### Part 2: `ValidFlat` wrapper around `preprocess_spec` -/

structure ValidFlat {n : ℕ} (H : Market (Fin n)) (I : HassePres n) (F : Flat) : Prop where
  off_size : F.off.size = n + 1
  gid_size : F.gid.size = F.M
  own_size : F.own.size = F.M
  upF_size : F.upF.size = F.M
  dnF_size : F.dnF.size = F.M
  off_zero : F.off.getD 0 0 = 0
  off_end : F.off.getD n 0 = F.M
  off_step : ∀ a : Fin n, F.off.getD (a.val + 1) 0 = F.off.getD a.val 0 + (I.verts a).length
  node_spec : ∀ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length),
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
  size_eq : F.M + ∑ v : Fin F.M, (F.upF.getD v.val #[]).size = I.size
  dnF_sum_eq : ∑ v : Fin F.M, (F.dnF.getD v.val #[]).size = ∑ v : Fin F.M, (F.upF.getD v.val #[]).size

lemma ValidFlat.off_mono {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) : ∀ i j, i ≤ j → j ≤ n → F.off.getD i 0 ≤ F.off.getD j 0 := by
  intro i j hij hjn
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    rw [hi0]
  | succ j ih =>
    by_cases h : i ≤ j
    · have h1 := ih h (by omega)
      have h2 := hF.off_step ⟨j, by omega⟩
      dsimp only at h2; omega
    · have hij' : i = j + 1 := by omega
      rw [hij']

lemma ValidFlat.node_decompose {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (v : ℕ) (hv : v < F.M) :
    ∃ (a : Fin n) (i : ℕ) (hi : i < (I.verts a).length), v = F.off.getD a.val 0 + i := by
  have hex : ∃ k ≤ n, v < F.off.getD k 0 := ⟨n, le_rfl, hF.off_end.symm ▸ hv⟩
  set k := Nat.find hex
  have hk_spec : k ≤ n ∧ v < F.off.getD k 0 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0; have hk0 : k = 0 := by omega
    have h2 := hk_spec.2; rw [hk0, hF.off_zero] at h2; omega
  have hk_prev : F.off.getD (k - 1) 0 ≤ v := by
    by_contra hlt
    exact Nat.find_min hex (by omega : k - 1 < k) ⟨by omega, by omega⟩
  let a : Fin n := ⟨k - 1, by omega⟩
  have hstep := hF.off_step a
  have hav : a.val = k - 1 := rfl
  have hk_eq : a.val + 1 = k := by omega
  rw [hk_eq] at hstep
  have hk_prev' : F.off.getD a.val 0 ≤ v := by rw [hav]; exact hk_prev
  exact ⟨a, v - F.off.getD a.val 0, by omega, by omega⟩

lemma ValidFlat.own_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.own.getD v 0 < n := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  rw [(hF.node_spec a i hi).2.1]; exact a.isLt

lemma ValidFlat.gid_lt {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v : ℕ} (hv : v < F.M) : F.gid.getD v 0 < n := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  rw [(hF.node_spec a i hi).2.2]; exact ((I.verts a)[i]).isLt

lemma ValidFlat.upF_lt_and_own {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {v w : ℕ} (hv : v < F.M) (hw : w ∈ (F.upF.getD v #[]).toList) :
    w < F.M ∧ F.own.getD w 0 = F.own.getD v 0 := by
  obtain ⟨a, i, hi, rfl⟩ := hF.node_decompose v hv
  obtain ⟨j, hj, rfl, _⟩ := (hF.upF_mem a i hi w).mp hw
  have ⟨hlt, how, _⟩ := hF.node_spec a j hj
  have ⟨_, hov, _⟩ := hF.node_spec a i hi
  exact ⟨hlt, by rw [how, hov]⟩

lemma ValidFlat.n_le_M {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) : n ≤ F.M := by
  have hle : ∀ k ≤ n, k ≤ F.off.getD k 0 := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := ih (by omega)
      have h2 := hF.off_step ⟨k, hk⟩
      dsimp only at h2
      have hpos : 0 < (I.verts ⟨k, hk⟩).length :=
        List.length_pos_of_mem (((hI ⟨k, hk⟩).2.1 ⟨k, hk⟩).mpr ((H.isStrictOrder _).irrefl _))
      omega
  rw [← hF.off_end]; exact hle n le_rfl

/-! ### Part 3: Amortized potential and invariants for `TTCSt` -/

/-- Global potential for `TTCSt` (with pushed set `P` and retired set `R`). -/
def phiSt (n : ℕ) (F : Flat) (st : TTCSt) (P R : Finset (Fin F.M)) : ℕ :=
  15 * (F.M - (P ∪ R).card) +
  4 * (∑ v ∈ Finset.univ \ R, (F.dnF.getD v.val #[]).size) +
  4 * (∑ a : Fin n, (st.Ust.getD a.val #[]).size) +
  4 * (∑ b ∈ Finset.univ.filter (fun b : Fin n => st.present.getD b.val false = true),
        (st.occ.getD b.val #[]).size)

def aliveCount (n : ℕ) (st : TTCSt) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => st.present.getD a.val false = true)).card

/-- Structural invariant of `TTCSt` needed for linear-time cost & fuel bounds. -/
structure TTCInv {n : ℕ} (F : Flat) (init : Finset (Fin n))
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M)) : Prop where
  present_sz : st.present.size = n
  cnt_sz : st.cnt.size = F.M
  Ust_sz : st.Ust.size = n
  occ_sz : st.occ.size = n
  work_lt : ∀ v ∈ st.work.toList, v < F.M
  work_nodup : st.work.toList.Nodup
  work_disj : ∀ v (hv : v < F.M), v ∈ st.work.toList →
    ⟨v, hv⟩ ∉ Pushed ∧ ⟨v, hv⟩ ∉ Retired ∧
    (∃ ha : F.own.getD v 0 < n, ⟨F.own.getD v 0, ha⟩ ∈ init ∧
      st.present.getD (F.own.getD v 0) false = true)
  Ust_nodup : ∀ a < n, (st.Ust.getD a #[]).toList.Nodup
  Ust_spec : ∀ a < n, ∀ v ∈ (st.Ust.getD a #[]).toList,
    ∃ hv : v < F.M, F.own.getD v 0 = a ∧ ⟨v, hv⟩ ∈ Pushed
  occ_nodup : ∀ b < n, (st.occ.getD b #[]).toList.Nodup
  occ_spec : ∀ b < n, ∀ v,
    v ∈ (st.occ.getD b #[]).toList ↔
      ∃ hv : v < F.M, F.gid.getD v 0 = b ∧ ⟨v, hv⟩ ∈ Pushed
  retired_not_present : ∀ v : Fin F.M, v ∈ Retired →
    st.present.getD (F.own.getD v.val 0) false = true →
    st.present.getD (F.gid.getD v.val 0) false = false
  cnt_spec : ∀ v : Fin F.M, ∀ (ha : F.own.getD v.val 0 < n),
    ⟨F.own.getD v.val 0, ha⟩ ∈ init →
    st.present.getD (F.own.getD v.val 0) false = true →
    st.cnt.getD v.val 0 =
      ((F.upF.getD v.val #[]).toList.filter (fun w => ¬ ∃ hw : w < F.M, ⟨w, hw⟩ ∈ Retired)).length
  cnt_zero_iff : ∀ v : Fin F.M, ∀ (ha : F.own.getD v.val 0 < n),
    ⟨F.own.getD v.val 0, ha⟩ ∈ init →
    st.present.getD (F.own.getD v.val 0) false = true →
    (st.cnt.getD v.val 0 = 0 ↔ v.val ∈ st.work.toList ∨ v ∈ Pushed ∨ v ∈ Retired)
  stage_init : ∀ v : Fin F.M, (v ∈ Pushed ∨ v ∈ Retired) →
    ∃ ha : F.own.getD v.val 0 < n, ⟨F.own.getD v.val 0, ha⟩ ∈ init

lemma sum_sdiff_insert {M : ℕ} (R : Finset (Fin M)) (v : Fin M) (hv : v ∉ R) (f : Fin M → ℕ) :
    (∑ x ∈ Finset.univ \ insert v R, f x) + f v = ∑ x ∈ Finset.univ \ R, f x := by
  have hmem : v ∈ Finset.univ \ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
  have heq : Finset.univ \ insert v R = (Finset.univ \ R).erase v := by
    ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  rw [heq, Finset.sum_erase_add _ _ hmem]

lemma sum_fin_modify_push {n : ℕ} (A : Array (Array ℕ)) (hsz : A.size = n)
    (a : ℕ) (ha : a < n) (x : ℕ) :
    ∑ u : Fin n, ((A.modify a (·.push x)).getD u.val #[]).size =
    (∑ u : Fin n, (A.getD u.val #[]).size) + 1 := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun u : Fin n => ((A.modify a (·.push x)).getD u.val #[]).size) (Finset.mem_univ ⟨a, ha⟩)
  have hsplit2 := Finset.add_sum_erase Finset.univ
    (fun u : Fin n => (A.getD u.val #[]).size) (Finset.mem_univ ⟨a, ha⟩)
  rw [← hsplit, ← hsplit2]
  have hrest : ∑ u ∈ (Finset.univ : Finset (Fin n)).erase ⟨a, ha⟩,
        ((A.modify a (·.push x)).getD u.val #[]).size =
      ∑ u ∈ (Finset.univ : Finset (Fin n)).erase ⟨a, ha⟩, (A.getD u.val #[]).size := by
    apply Finset.sum_congr rfl; intro u hu
    have hne : u.val ≠ a := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
    rw [getD_modify]; simp [hne]
  rw [hrest, getD_modify]; simp only [true_and, hsz, ha, ↓reduceIte, Array.size_push]; omega

lemma sum_filter_modify_push {n : ℕ} (S : Finset (Fin n)) (A : Array (Array ℕ)) (hsz : A.size = n)
    (b : Fin n) (hb : b ∈ S) (x : ℕ) :
    ∑ u ∈ S, ((A.modify b.val (·.push x)).getD u.val #[]).size =
    (∑ u ∈ S, (A.getD u.val #[]).size) + 1 := by
  have h1 := Finset.add_sum_erase S (fun u : Fin n => ((A.modify b.val (·.push x)).getD u.val #[]).size) hb
  have h2 := Finset.add_sum_erase S (fun u : Fin n => (A.getD u.val #[]).size) hb
  rw [← h1, ← h2]
  have hrest : ∑ u ∈ S.erase b, ((A.modify b.val (·.push x)).getD u.val #[]).size =
      ∑ u ∈ S.erase b, (A.getD u.val #[]).size := by
    apply Finset.sum_congr rfl; intro u hu
    have hne : u.val ≠ b.val := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
    rw [getD_modify]; simp [hne]
  rw [hrest, getD_modify]; simp only [true_and, hsz, b.isLt, ↓reduceIte, Array.size_push]; omega

lemma sum_fin_setIfInBounds {n : ℕ} (A : Array (Array ℕ)) (hsz : A.size = n)
    (a : ℕ) (ha : a < n) (v : Array ℕ) :
    (∑ u : Fin n, ((A.setIfInBounds a v).getD u.val #[]).size) + (A.getD a #[]).size =
    (∑ u : Fin n, (A.getD u.val #[]).size) + v.size := by
  have h1 := Finset.add_sum_erase Finset.univ
    (fun u : Fin n => ((A.setIfInBounds a v).getD u.val #[]).size) (Finset.mem_univ ⟨a, ha⟩)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun u : Fin n => (A.getD u.val #[]).size) (Finset.mem_univ ⟨a, ha⟩)
  rw [← h1, ← h2]
  have hrest : ∑ u ∈ (Finset.univ : Finset (Fin n)).erase ⟨a, ha⟩,
        ((A.setIfInBounds a v).getD u.val #[]).size =
      ∑ u ∈ (Finset.univ : Finset (Fin n)).erase ⟨a, ha⟩, (A.getD u.val #[]).size := by
    apply Finset.sum_congr rfl; intro u hu
    have hne : u.val ≠ a := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
    rw [getD_setIfInBounds]; simp [hne]
  rw [hrest, getD_setIfInBounds]; simp only [true_and, hsz, ha, ↓reduceIte]; omega

lemma filter_length_insert {M : ℕ} (l : List ℕ) (hnd : l.Nodup)
    (R : Finset (Fin M)) (v : Fin M) (hvR : v ∉ R) :
    (l.filter (fun w => ¬ ∃ hw : w < M, ⟨w, hw⟩ ∈ insert v R)).length =
    (l.filter (fun w => ¬ ∃ hw : w < M, ⟨w, hw⟩ ∈ R)).length -
      if v.val ∈ l then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
    have ih' := ih hxs_nd
    by_cases hxv : x = v.val
    · subst hxv
      have h1 : ¬ ∃ hw : v.val < M, ⟨v.val, hw⟩ ∈ R := by rintro ⟨_, hm⟩; exact hvR hm
      have h2 : ∃ hw : v.val < M, ⟨v.val, hw⟩ ∈ insert v R := ⟨v.isLt, Finset.mem_insert_self ..⟩
      simp only [List.filter_cons, h1, h2, decide_true, decide_false, not_true_eq_false,
        not_false_eq_true, Bool.false_eq_true, List.length_cons, List.mem_cons, true_or, ↓reduceIte]
      simp only [hx_not, ↓reduceIte, Nat.sub_zero] at ih'
      omega
    · have hiff : (∃ hw : x < M, ⟨x, hw⟩ ∈ insert v R) ↔ (∃ hw : x < M, ⟨x, hw⟩ ∈ R) := by
        constructor
        · rintro ⟨hw, hm⟩
          rcases Finset.mem_insert.mp hm with heq | hm
          · exact absurd (congrArg Fin.val heq) hxv
          · exact ⟨hw, hm⟩
        · rintro ⟨hw, hm⟩; exact ⟨hw, Finset.mem_insert_of_mem hm⟩
      have hne : (v.val ∈ x :: xs) ↔ (v.val ∈ xs) := by simp [Ne.symm hxv]
      by_cases hR : ∃ hw : x < M, ⟨x, hw⟩ ∈ R
      · have hR' : ∃ hw : x < M, ⟨x, hw⟩ ∈ insert v R := hiff.mpr hR
        simp only [List.filter_cons, hR, hR', not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, hne]
        exact ih'
      · have hR' : ¬ ∃ hw : x < M, ⟨x, hw⟩ ∈ insert v R := fun h => hR (hiff.mp h)
        simp only [List.filter_cons, hR, hR', not_false_eq_true, decide_true, ↓reduceIte, List.length_cons, hne]
        by_cases hvm : v.val ∈ xs
        · simp only [hvm, ↓reduceIte] at ih' ⊢
          have hpos : 0 < (xs.filter (fun w => ¬ ∃ hw : w < M, ⟨w, hw⟩ ∈ R)).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hvm, by simp [hvR]⟩)
          omega
        · simp only [hvm, ↓reduceIte, Nat.sub_zero] at ih' ⊢
          omega

/-- Retiring a node `v` by scanning `dnF[v]` preserves `TTCInv` and costs exactly `4 * |dnF[v]|`. -/
lemma retire_dnF_loop {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {init : Finset (Fin n)}
    (st : TTCSt) (work0 : Array ℕ) (Pushed Retired : Finset (Fin F.M)) (v : Fin F.M) (c : ℕ)
    (hpresent_sz : st.present.size = n) (hcnt_sz : st.cnt.size = F.M)
    (hUst_sz : st.Ust.size = n) (hocc_sz : st.occ.size = n)
    (hwork0_lt : ∀ w ∈ work0.toList, w < F.M)
    (hwork0_nd : work0.toList.Nodup)
    (hwork0_disj : ∀ w (hw : w < F.M), w ∈ work0.toList →
      ⟨w, hw⟩ ∉ Pushed ∧ ⟨w, hw⟩ ∉ insert v Retired ∧
      (∃ ha : F.own.getD w 0 < n, ⟨F.own.getD w 0, ha⟩ ∈ init ∧
        st.present.getD (F.own.getD w 0) false = true))
    (hUst_nd : ∀ a < n, (st.Ust.getD a #[]).toList.Nodup)
    (hUst_sp : ∀ a < n, ∀ x ∈ (st.Ust.getD a #[]).toList,
      ∃ hx : x < F.M, F.own.getD x 0 = a ∧ ⟨x, hx⟩ ∈ Pushed)
    (hocc_nd : ∀ b < n, (st.occ.getD b #[]).toList.Nodup)
    (hocc_sp : ∀ b < n, ∀ x,
      x ∈ (st.occ.getD b #[]).toList ↔
        ∃ hx : x < F.M, F.gid.getD x 0 = b ∧ ⟨x, hx⟩ ∈ Pushed)
    (hret_np : ∀ x : Fin F.M, x ∈ Retired →
      st.present.getD (F.own.getD x.val 0) false = true →
      st.present.getD (F.gid.getD x.val 0) false = false)
    (hcnt_sp : ∀ x : Fin F.M, ∀ (ha : F.own.getD x.val 0 < n),
      ⟨F.own.getD x.val 0, ha⟩ ∈ init →
      st.present.getD (F.own.getD x.val 0) false = true →
      st.cnt.getD x.val 0 =
        ((F.upF.getD x.val #[]).toList.filter (fun u => ¬ ∃ hu : u < F.M, ⟨u, hu⟩ ∈ Retired)).length)
    (hcnt_z : ∀ x : Fin F.M, ∀ (ha : F.own.getD x.val 0 < n),
      ⟨F.own.getD x.val 0, ha⟩ ∈ init →
      st.present.getD (F.own.getD x.val 0) false = true →
      (st.cnt.getD x.val 0 = 0 ↔ x.val ∈ work0.toList ∨ x ∈ Pushed ∨ x ∈ insert v Retired))
    (hstage_init : ∀ x : Fin F.M, (x ∈ Pushed ∨ x ∈ Retired) →
      ∃ ha : F.own.getD x.val 0 < n, ⟨F.own.getD x.val 0, ha⟩ ∈ init)
    (hv_not_R : v ∉ Retired)
    (hv_own_init : ∃ ha : F.own.getD v.val 0 < n, ⟨F.own.getD v.val 0, ha⟩ ∈ init)
    (hv_own_pr : st.present.getD (F.own.getD v.val 0) false = true)
    (hv_gid_pr : st.present.getD (F.gid.getD v.val 0) false = false) :
    let res := (forL (F.dnF.getD v.val #[]).toList (st.cnt, work0) fun (cnt, work) w => do
      let c0 ← rd cnt w 0
      let cnt ← wr cnt w (c0 - 1)
      if c0 - 1 = 0 then
        let work ← push work w
        pure (cnt, work)
      else opn 1 (cnt, work)).run c
    res.2 = c + 4 * (F.dnF.getD v.val #[]).size ∧
    TTCInv F init { st with cnt := res.1.1, work := res.1.2 } Pushed (insert v Retired) := by
  let ins := (F.dnF.getD v.val #[]).toList
  have hins_nd : ins.Nodup := hF.dnF_nodup v.val v.isLt
  let fbody : Array ℕ × Array ℕ → ℕ → Prog (Array ℕ × Array ℕ) := fun (cnt, work) w => do
    let c0 ← rd cnt w 0
    let cnt ← wr cnt w (c0 - 1)
    if c0 - 1 = 0 then
      let work ← push work w
      pure (cnt, work)
    else opn 1 (cnt, work)
  have hstep := forL_ind ins (st.cnt, work0) c fbody
    (fun pre _ cw c' =>
      c' = c + 4 * pre.length ∧
      cw.1.size = F.M ∧
      (∀ w ∈ cw.2.toList, w < F.M) ∧
      cw.2.toList.Nodup ∧
      (∀ w (hw : w < F.M), w ∈ cw.2.toList →
        ⟨w, hw⟩ ∉ Pushed ∧ ⟨w, hw⟩ ∉ insert v Retired ∧
        (∃ ha : F.own.getD w 0 < n, ⟨F.own.getD w 0, ha⟩ ∈ init ∧
          st.present.getD (F.own.getD w 0) false = true)) ∧
      (∀ w : Fin F.M, ∀ (ha : F.own.getD w.val 0 < n),
        ⟨F.own.getD w.val 0, ha⟩ ∈ init →
        st.present.getD (F.own.getD w.val 0) false = true →
        cw.1.getD w.val 0 =
          ((F.upF.getD w.val #[]).toList.filter (fun u => ¬ ∃ hu : u < F.M, ⟨u, hu⟩ ∈ Retired)).length -
            (if w.val ∈ pre then 1 else 0)) ∧
      (∀ w : Fin F.M, ∀ (ha : F.own.getD w.val 0 < n),
        ⟨F.own.getD w.val 0, ha⟩ ∈ init →
        st.present.getD (F.own.getD w.val 0) false = true →
        (cw.1.getD w.val 0 = 0 ↔ w.val ∈ cw.2.toList ∨ w ∈ Pushed ∨ w ∈ insert v Retired)))
    (⟨by simp, hcnt_sz, hwork0_lt, hwork0_nd, hwork0_disj,
      fun w ha hwi hwp => by simp [hcnt_sp w ha hwi hwp], hcnt_z⟩)
    (fun pre w suf cw c1 hpre ⟨hc1, hcsz, hwlt, hwnd, hwdisj, hcspec, hczero⟩ => by
      have hw_in_dnF : w ∈ ins := by rw [← hpre]; simp
      have hw_lt : w < F.M := hF.dnF_lt v.val v.isLt w hw_in_dnF
      have hv_in_upF : v.val ∈ (F.upF.getD w #[]).toList :=
        ((hF.dnF_mem w hw_lt v.val).mp hw_in_dnF).2
      have hw_own : F.own.getD w 0 = F.own.getD v.val 0 :=
        (hF.upF_lt_and_own hw_lt hv_in_upF).2.symm
      obtain ⟨ha_v, hinit_v⟩ := hv_own_init
      have ha_w : F.own.getD w 0 < n := hw_own ▸ ha_v
      have hinit_w : ⟨F.own.getD w 0, ha_w⟩ ∈ init := by
        convert hinit_v using 1; exact Fin.ext hw_own
      have hpr_w : st.present.getD (F.own.getD w 0) false = true := hw_own ▸ hv_own_pr
      have hw_not_pre : w ∉ pre := by
        have hnd := hins_nd; rw [← hpre] at hnd
        intro hwp; exact (List.nodup_append.mp hnd).2.2 w hwp w (List.mem_cons_self ..) rfl
      have hcw_eq : cw.1.getD w 0 =
          ((F.upF.getD w #[]).toList.filter (fun u => ¬ ∃ hu : u < F.M, ⟨u, hu⟩ ∈ Retired)).length := by
        have := hcspec ⟨w, hw_lt⟩ ha_w hinit_w hpr_w
        simp only [hw_not_pre, ↓reduceIte, Nat.sub_zero] at this; exact this
      have hcw_pos : 0 < cw.1.getD w 0 := by
        rw [hcw_eq]; exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hv_in_upF, by simp [hv_not_R]⟩)
      have hw_not_stage : w ∉ cw.2.toList ∧ ⟨w, hw_lt⟩ ∉ Pushed ∧ ⟨w, hw_lt⟩ ∉ insert v Retired := by
        have hnz : cw.1.getD w 0 ≠ 0 := by omega
        have := (hczero ⟨w, hw_lt⟩ ha_w hinit_w hpr_w).not.mp hnz
        push Not at this; exact this
      set c0 := cw.1.getD w 0
      have hrun_step : (fbody cw w).run (c1 + 1) =
          ((cw.1.setIfInBounds w (c0 - 1), if c0 - 1 = 0 then cw.2.push w else cw.2), c1 + 4) := by
        by_cases h0 : c0 - 1 = 0 <;>
          simp only [fbody, run_bind, run_rd, run_wr, run_push, run_opn, run_pure, h0, ↓reduceIte, c0]
      rw [hrun_step]
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
        by simp [hcsz], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        by_cases h0 : c0 - 1 = 0
        · simp only [h0, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hwlt x hx
          · exact hw_lt
        · simp only [h0, ↓reduceIte] at hx; exact hwlt x hx
      · by_cases h0 : c0 - 1 = 0
        · simp only [h0, ↓reduceIte, Array.toList_push, List.nodup_append]
          exact ⟨hwnd, List.nodup_singleton _, fun x hx y hy hxy => by
            simp at hy; subst hy; subst hxy; exact hw_not_stage.1 hx⟩
        · simp only [h0, ↓reduceIte]; exact hwnd
      · intro x hx hmem
        by_cases h0 : c0 - 1 = 0
        · simp only [h0, ↓reduceIte, Array.toList_push, List.mem_append, List.mem_singleton] at hmem
          rcases hmem with hmem | rfl
          · exact hwdisj x hx hmem
          · exact ⟨hw_not_stage.2.1, hw_not_stage.2.2, ⟨ha_w, hinit_w, hpr_w⟩⟩
        · simp only [h0, ↓reduceIte] at hmem; exact hwdisj x hx hmem
      · intro x ha_x hinit_x hpr_x
        rw [getD_setIfInBounds]
        by_cases hxw : x.val = w
        · have hx_eq : x = ⟨w, hw_lt⟩ := Fin.ext hxw
          subst hx_eq
          simp only [true_and, hcsz, hw_lt, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
          rw [hcw_eq]
        · simp only [hxw, false_and, ↓reduceIte, List.mem_append, List.mem_singleton, or_false]
          exact hcspec x ha_x hinit_x hpr_x
      · intro x ha_x hinit_x hpr_x
        rw [getD_setIfInBounds]
        by_cases hxw : x.val = w
        · have hx_eq : x = ⟨w, hw_lt⟩ := Fin.ext hxw
          subst hx_eq
          simp only [true_and, hcsz, hw_lt, ↓reduceIte]
          by_cases h0 : c0 - 1 = 0
          · simp [h0, Array.toList_push]
          · simp [h0, hw_not_stage.1, hw_not_stage.2.1, hw_not_stage.2.2]
        · simp only [hxw, false_and, ↓reduceIte]
          rw [hczero x ha_x hinit_x hpr_x]
          by_cases h0 : c0 - 1 = 0
          · simp [h0, Array.toList_push, hxw]
          · simp [h0])
  obtain ⟨hc_eq, hcsz, hwlt, hwnd, hwdisj, hcspec, hczero⟩ := hstep
  refine ⟨by rw [← Array.length_toList]; exact hc_eq,
    { present_sz := hpresent_sz, cnt_sz := hcsz, Ust_sz := hUst_sz, occ_sz := hocc_sz,
      work_lt := hwlt, work_nodup := hwnd, work_disj := hwdisj,
      Ust_nodup := hUst_nd, Ust_spec := hUst_sp, occ_nodup := hocc_nd, occ_spec := hocc_sp,
      retired_not_present := fun w hw hpr => by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hv_gid_pr
        · exact hret_np w hw hpr
      cnt_spec := fun w ha hinit hpr => by
        rw [hcspec w ha hinit hpr, filter_length_insert _ (hF.upF_nodup w.val w.isLt) Retired v hv_not_R]
        have hiff : w.val ∈ ins ↔ v.val ∈ (F.upF.getD w.val #[]).toList := by
          simpa [ins] using (hF.dnF_mem w.val w.isLt v.val).trans (and_iff_right v.isLt)
        simp [hiff]
      cnt_zero_iff := hczero
      stage_init := fun w hw => by
        rcases hw with hw | hw
        · exact hstage_init w (Or.inl hw)
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hv_own_init
          · exact hstage_init w (Or.inr hw) }⟩

/-- Amortized spec of `ttcSettle`: `c' + phiSt' ≤ c + phiSt + 2`, `work = #[]`, `present` unchanged. -/
lemma ttcSettle_cost {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {init : Finset (Fin n)}
    (fuel : ℕ) (hfuel : F.M < fuel)
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M)) (c : ℕ)
    (hinv : TTCInv F init st Pushed Retired) :
    let res := (ttcSettle F fuel st).run c
    res.1.present = st.present ∧ res.1.work.toList = [] ∧
    ∃ P' R', Pushed ⊆ P' ∧ Retired ⊆ R' ∧
      TTCInv F init res.1 P' R' ∧
      res.2 + phiSt n F res.1 P' R' ≤ c + phiSt n F st Pushed Retired + 2 := by
  let body : TTCSt → Prog (Option TTCSt) := fun s => do
    let (top, work) ← pop s.work
    match top with
    | none => pure none
    | some v => do
      let h ← rd F.gid v 0
      let pr ← rd s.present h false
      if pr then
        let a ← rd F.own v 0
        let Ust ← pushAt s.Ust a v
        let occ ← pushAt s.occ h v
        pure (some { s with work := work, Ust := Ust, occ := occ })
      else
        let ins ← rd F.dnF v #[]
        let (cnt, work) ← forL ins.toList (s.cnt, work) fun (cnt, work) w => do
          let c ← rd cnt w 0
          let cnt ← wr cnt w (c - 1)
          if c - 1 = 0 then
            let work ← push work w
            pure (cnt, work)
          else opn 1 (cnt, work)
        pure (some { s with cnt := cnt, work := work })
  let B := c + phiSt n F st Pushed Retired
  let P_loop : ℕ → TTCSt → ℕ → Prop := fun m s c1 =>
    s.present = st.present ∧
    ∃ P' R', Pushed ⊆ P' ∧ Retired ⊆ R' ∧
      TTCInv F init s P' R' ∧
      c1 + phiSt n F s P' R' ≤ B ∧
      m = F.M - (P' ∪ R').card
  let Q_loop : TTCSt → ℕ → Prop := fun s c1 =>
    s.present = st.present ∧ s.work.toList = [] ∧
    ∃ P' R', Pushed ⊆ P' ∧ Retired ⊆ R' ∧
      TTCInv F init s P' R' ∧ c1 + phiSt n F s P' R' ≤ B + 2
  have hmain := whileF_ind P_loop Q_loop body
    (fun m s c1 ⟨hpr_eq, P', R', hPP', hRR', hinv', hcost, hm⟩ => by
      cases htop : s.work.back? with
      | none =>
        have hempty : s.work.toList = [] := (back?_none_iff s.work).mp htop
        have hstep : (body s).run (c1 + 1) = (none, c1 + 2) := by
          simp only [body, run_bind, run_pop, htop, run_pure]
        rw [hstep]
        exact ⟨hpr_eq, hempty, P', R', hPP', hRR', hinv', by omega⟩
      | some v =>
        have hlist := back?_some_toList s.work v htop
        have hv_mem : v ∈ s.work.toList := by rw [hlist]; simp
        have hv_lt : v < F.M := hinv'.work_lt v hv_mem
        have hv_not_pop : v ∉ s.work.pop.toList := by
          have hnd := hinv'.work_nodup; rw [hlist, List.nodup_append] at hnd
          intro h; exact hnd.2.2 v h v (List.mem_cons_self ..) rfl
        have hpop_nd : s.work.pop.toList.Nodup := by
          have hnd := hinv'.work_nodup; rw [hlist, List.nodup_append] at hnd; exact hnd.1
        have hpop_sub : ∀ x ∈ s.work.pop.toList, x ∈ s.work.toList := fun x hx => by
          rw [hlist]; exact List.mem_append_left _ hx
        let vf : Fin F.M := ⟨v, hv_lt⟩
        obtain ⟨hv_not_P, hv_not_R, ha_v, hinit_v, hown_pr⟩ := hinv'.work_disj v hv_lt hv_mem
        have hcard_lt : (P' ∪ R').card < F.M := by
          have h1 : (P' ∪ R') ⊂ Finset.univ := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨Finset.subset_univ _, fun heq => ?_⟩
            rcases Finset.mem_union.mp (heq ▸ Finset.mem_univ vf) with h | h
            · exact hv_not_P h
            · exact hv_not_R h
          simpa using Finset.card_lt_card h1
        have hgid_lt : F.gid.getD v 0 < n := hF.gid_lt hv_lt
        by_cases hpr : s.present.getD (F.gid.getD v 0) false = true
        · have hstep : (body s).run (c1 + 1) =
              (some { s with work := s.work.pop,
                             Ust := s.Ust.modify (F.own.getD v 0) (·.push v),
                             occ := s.occ.modify (F.gid.getD v 0) (·.push v) }, c1 + 7) := by
            simp only [body, run_bind, run_pop, htop, run_rd, hpr, ↓reduceIte, run_pushAt, run_pure]
          rw [hstep]
          have hcard_inc : (insert vf P' ∪ R').card = (P' ∪ R').card + 1 := by
            rw [Finset.insert_union, Finset.card_insert_of_notMem]; simp [vf, hv_not_P, hv_not_R]
          have hust_inc := sum_fin_modify_push s.Ust hinv'.Ust_sz (F.own.getD v 0) ha_v v
          have hocc_inc := sum_filter_modify_push
            (Finset.univ.filter (fun b : Fin n => s.present.getD b.val false = true))
            s.occ hinv'.occ_sz ⟨F.gid.getD v 0, hgid_lt⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr⟩) v
          let s_next : TTCSt :=
            { s with work := s.work.pop,
                     Ust := s.Ust.modify (F.own.getD v 0) (·.push v),
                     occ := s.occ.modify (F.gid.getD v 0) (·.push v) }
          have hphi : phiSt n F s_next (insert vf P') R' + 7 = phiSt n F s P' R' := by
            simp only [phiSt, s_next, hcard_inc, hust_inc, hocc_inc]; omega
          have hcost_next : c1 + 7 + phiSt n F s_next (insert vf P') R' ≤ B := by omega
          refine ⟨F.M - (insert vf P' ∪ R').card, by omega, hpr_eq,
            insert vf P', R', hPP'.trans (Finset.subset_insert _ _), hRR', ?_, hcost_next, rfl⟩
          exact
            { present_sz := hinv'.present_sz, cnt_sz := hinv'.cnt_sz,
              Ust_sz := by simp [hinv'.Ust_sz], occ_sz := by simp [hinv'.occ_sz],
              work_lt := fun x hx => hinv'.work_lt x (hpop_sub x hx), work_nodup := hpop_nd,
              work_disj := fun x hx hmem => by
                obtain ⟨h1, h2, h3⟩ := hinv'.work_disj x hx (hpop_sub x hmem)
                refine ⟨fun hm => ?_, h2, h3⟩
                rcases Finset.mem_insert.mp hm with heq | hm
                · rw [show x = v from congrArg Fin.val heq] at hmem; exact hv_not_pop hmem
                · exact h1 hm
              Ust_nodup := fun a ha => by
                rw [getD_modify]
                by_cases heq : a = F.own.getD v 0
                · subst heq
                  simp only [true_and, hinv'.Ust_sz, ha_v, ↓reduceIte, Array.toList_push, List.nodup_append]
                  refine ⟨hinv'.Ust_nodup _ ha_v, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
                  simp at hy; rw [hy] at hxy; rw [hxy] at hx
                  exact hv_not_P (hinv'.Ust_spec _ ha_v v hx).2.2
                · simp only [heq, false_and, ↓reduceIte]; exact hinv'.Ust_nodup a ha
              Ust_spec := fun a ha x hx => by
                rw [getD_modify] at hx
                by_cases heq : a = F.own.getD v 0
                · subst heq
                  simp only [true_and, hinv'.Ust_sz, ha_v, ↓reduceIte, Array.toList_push,
                    List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · obtain ⟨hxlt, ho, hPm⟩ := hinv'.Ust_spec _ ha_v x hx
                    exact ⟨hxlt, ho, Finset.mem_insert_of_mem hPm⟩
                  · exact ⟨hv_lt, rfl, Finset.mem_insert_self ..⟩
                · simp only [heq, false_and, ↓reduceIte] at hx
                  obtain ⟨hxlt, ho, hPm⟩ := hinv'.Ust_spec a ha x hx
                  exact ⟨hxlt, ho, Finset.mem_insert_of_mem hPm⟩
              occ_nodup := fun b hb => by
                rw [getD_modify]
                by_cases heq : b = F.gid.getD v 0
                · subst heq
                  simp only [true_and, hinv'.occ_sz, hgid_lt, ↓reduceIte, Array.toList_push, List.nodup_append]
                  refine ⟨hinv'.occ_nodup _ hgid_lt, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
                  simp at hy; rw [hy] at hxy; rw [hxy] at hx
                  exact hv_not_P ((hinv'.occ_spec _ hgid_lt v).mp hx).2.2
                · simp only [heq, false_and, ↓reduceIte]; exact hinv'.occ_nodup b hb
              occ_spec := fun b hb x => by
                rw [getD_modify]
                by_cases heq : b = F.gid.getD v 0
                · subst heq
                  simp only [true_and, hinv'.occ_sz, hgid_lt, ↓reduceIte, Array.toList_push,
                    List.mem_append, List.mem_singleton, hinv'.occ_spec _ hgid_lt]
                  constructor
                  · rintro (⟨hxlt, hg, hPm⟩ | rfl)
                    · exact ⟨hxlt, hg, Finset.mem_insert_of_mem hPm⟩
                    · exact ⟨hv_lt, rfl, Finset.mem_insert_self ..⟩
                  · rintro ⟨hxlt, hg, hPm⟩
                    rcases Finset.mem_insert.mp hPm with hxv | hPm
                    · exact Or.inr (congrArg Fin.val hxv)
                    · exact Or.inl ⟨hxlt, hg, hPm⟩
                · simp only [heq, false_and, ↓reduceIte, hinv'.occ_spec b hb]
                  constructor
                  · rintro ⟨hxlt, hg, hPm⟩; exact ⟨hxlt, hg, Finset.mem_insert_of_mem hPm⟩
                  · rintro ⟨hxlt, hg, hPm⟩
                    rcases Finset.mem_insert.mp hPm with hxv | hPm
                    · rw [show x = v from congrArg Fin.val hxv] at hg; exact absurd hg.symm heq
                    · exact ⟨hxlt, hg, hPm⟩
              retired_not_present := hinv'.retired_not_present
              cnt_spec := hinv'.cnt_spec
              cnt_zero_iff := fun x hax hix hpx => by
                rw [hinv'.cnt_zero_iff x hax hix hpx, hlist]
                simp only [List.mem_append, List.mem_singleton, Finset.mem_insert]
                constructor
                · rintro ((h | h) | h | h)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (Or.inl (Fin.ext h)))
                  · exact Or.inr (Or.inl (Or.inr h))
                  · exact Or.inr (Or.inr h)
                · rintro (h | (rfl | h) | h)
                  · exact Or.inl (Or.inl h)
                  · exact Or.inl (Or.inr rfl)
                  · exact Or.inr (Or.inl h)
                  · exact Or.inr (Or.inr h)
              stage_init := fun x hx => by
                rcases hx with hx | hx
                · rcases Finset.mem_insert.mp hx with rfl | hx
                  · exact ⟨ha_v, hinit_v⟩
                  · exact hinv'.stage_init x (Or.inl hx)
                · exact hinv'.stage_init x (Or.inr hx) }
        · have hpr_f : s.present.getD (F.gid.getD v 0) false = false := Bool.eq_false_iff.mpr hpr
          let loop := forL (F.dnF.getD v #[]).toList (s.cnt, s.work.pop) fun (cnt, work) w => do
            let c0 ← rd cnt w 0
            let cnt ← wr cnt w (c0 - 1)
            if c0 - 1 = 0 then
              let work ← push work w
              pure (cnt, work)
            else opn 1 (cnt, work)
          have hstep : (body s).run (c1 + 1) =
              (some { s with cnt := (loop.run (c1 + 5)).1.1, work := (loop.run (c1 + 5)).1.2 },
                (loop.run (c1 + 5)).2) := by
            simp only [body, run_bind, run_pop, htop, run_rd, hpr_f, Bool.false_eq_true,
              ↓reduceIte, run_pure, loop]
          rw [hstep]
          have ⟨hloop_c, hinv_new⟩ := retire_dnF_loop hF s s.work.pop P' R' vf (c1 + 5)
            hinv'.present_sz hinv'.cnt_sz hinv'.Ust_sz hinv'.occ_sz
            (fun x hx => hinv'.work_lt x (hpop_sub x hx)) hpop_nd
            (fun x hx hmem => by
              obtain ⟨h1, h2, h3⟩ := hinv'.work_disj x hx (hpop_sub x hmem)
              refine ⟨h1, fun hm => ?_, h3⟩
              rcases Finset.mem_insert.mp hm with heq | hm
              · rw [show x = v from congrArg Fin.val heq] at hmem; exact hv_not_pop hmem
              · exact h2 hm)
            hinv'.Ust_nodup hinv'.Ust_spec hinv'.occ_nodup hinv'.occ_spec
            hinv'.retired_not_present hinv'.cnt_spec
            (fun x hax hix hpx => by
              rw [hinv'.cnt_zero_iff x hax hix hpx, hlist]
              simp only [List.mem_append, List.mem_singleton, Finset.mem_insert]
              constructor
              · rintro ((h | h) | h | h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr h))
              · rintro (h | h | (rfl | h))
                · exact Or.inl (Or.inl h)
                · exact Or.inr (Or.inl h)
                · exact Or.inl (Or.inr rfl)
                · exact Or.inr (Or.inr h))
            hinv'.stage_init hv_not_R ⟨ha_v, hinit_v⟩ hown_pr hpr_f
          have hcard_inc : (P' ∪ insert vf R').card = (P' ∪ R').card + 1 := by
            rw [Finset.union_insert, Finset.card_insert_of_notMem]; simp [vf, hv_not_P, hv_not_R]
          have hdn_dec := sum_sdiff_insert R' vf hv_not_R (fun x : Fin F.M => (F.dnF.getD x.val #[]).size)
          have hphi : phiSt n F { s with cnt := (loop.run (c1 + 5)).1.1, work := (loop.run (c1 + 5)).1.2 }
              P' (insert vf R') + 15 + 4 * (F.dnF.getD v #[]).size = phiSt n F s P' R' := by
            simp only [phiSt, hcard_inc]
            have : (∑ x ∈ Finset.univ \ insert vf R', (F.dnF.getD x.val #[]).size) +
                (F.dnF.getD v #[]).size = ∑ x ∈ Finset.univ \ R', (F.dnF.getD x.val #[]).size := hdn_dec
            omega
          have hcost_next : (loop.run (c1 + 5)).2 +
              phiSt n F { s with cnt := (loop.run (c1 + 5)).1.1, work := (loop.run (c1 + 5)).1.2 }
                P' (insert vf R') ≤ B := by
            have hls : (F.dnF.getD v #[]).toList.length = (F.dnF.getD v #[]).size := Array.length_toList
            change (loop.run (c1 + 5)).2 = c1 + 5 + 4 * (F.dnF.getD v #[]).size at hloop_c
            omega
          refine ⟨F.M - (P' ∪ insert vf R').card, by omega, hpr_eq,
            P', insert vf R', hPP', hRR'.trans (Finset.subset_insert _ _), hinv_new, hcost_next, rfl⟩)
    fuel (F.M - (Pushed ∪ Retired).card) st c (by omega)
    ⟨rfl, Pushed, Retired, Finset.Subset.refl _, Finset.Subset.refl _, hinv, le_rfl, rfl⟩
  exact hmain

/-- Amortized spec of `ttcRemove`: `c' + phiSt' ≤ c + phiSt + 4`. -/
lemma ttcRemove_cost {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) {init : Finset (Fin n)}
    (fuel : ℕ) (hfuel : F.M < fuel)
    (st : TTCSt) (Pushed Retired : Finset (Fin F.M)) (b : Fin n) (c : ℕ)
    (hinv : TTCInv F init st Pushed Retired)
    (hwork_empty : st.work.toList = [])
    (hb_pr : st.present.getD b.val false = true) :
    let res := (ttcRemove F fuel st b.val).run c
    res.1.present = st.present.setIfInBounds b.val false ∧ res.1.work.toList = [] ∧
    ∃ P' R', Pushed ⊆ P' ∧ Retired ⊆ R' ∧
      TTCInv F init res.1 P' R' ∧
      res.2 + phiSt n F res.1 P' R' ≤ c + phiSt n F st Pushed Retired + 4 := by
  let present1 := st.present.setIfInBounds b.val false
  have hpr1_sz : present1.size = n := by simp [present1, hinv.present_sz]
  have hpr1_get : ∀ x : ℕ, present1.getD x false = if x = b.val then false else st.present.getD x false := by
    intro x; simp only [present1, getD_setIfInBounds, hinv.present_sz, b.isLt, and_true]
  have hpr1_sub : ∀ x : ℕ, present1.getD x false = true → st.present.getD x false = true := by
    intro x hx; rw [hpr1_get] at hx
    by_cases h : x = b.val
    · rw [if_pos h] at hx; exact absurd hx Bool.false_ne_true
    · rw [if_neg h] at hx; exact hx
  -- Removing `b` from `Alive` drops `occAl` by `(st.occ.getD b.val #[]).size`!
  let st1 : TTCSt := { st with present := present1 }
  have hocc_drop :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n => present1.getD x.val false = true),
        (st.occ.getD x.val #[]).size) + (st.occ.getD b.val #[]).size =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n => st.present.getD x.val false = true),
        (st.occ.getD x.val #[]).size := by
    have hfilt : Finset.univ.filter (fun x : Fin n => present1.getD x.val false = true) =
        (Finset.univ.filter (fun x : Fin n => st.present.getD x.val false = true)).erase b := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, hpr1_get]
      by_cases hxb : x = b
      · subst hxb; simp
      · have hne : x.val ≠ b.val := fun h => hxb (Fin.ext h)
        simp [hxb, hne]
    rw [hfilt]
    exact Finset.sum_erase_add _ (fun x : Fin n => (st.occ.getD x.val #[]).size)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_pr⟩)
  have hphi_drop : phiSt n F st1 Pushed Retired + 4 * (st.occ.getD b.val #[]).size =
      phiSt n F st Pushed Retired := by
    simp only [phiSt, st1]; omega
  let os := (st.occ.getD b.val #[]).toList
  have hos_nd : os.Nodup := hinv.occ_nodup b.val b.isLt
  have hinv1 : TTCInv F init st1 Pushed Retired :=
    { present_sz := hpr1_sz, cnt_sz := hinv.cnt_sz, Ust_sz := hinv.Ust_sz, occ_sz := hinv.occ_sz,
      work_lt := hinv.work_lt, work_nodup := hinv.work_nodup,
      work_disj := fun v hv hm => by rw [hwork_empty] at hm; cases hm
      Ust_nodup := hinv.Ust_nodup, Ust_spec := hinv.Ust_spec,
      occ_nodup := hinv.occ_nodup, occ_spec := hinv.occ_spec,
      retired_not_present := fun v hv hpo => by
        have h0 := hinv.retired_not_present v hv (hpr1_sub _ hpo)
        rw [hpr1_get]; split_ifs
        · rfl
        · exact h0
      cnt_spec := fun v ha hi hpo => hinv.cnt_spec v ha hi (hpr1_sub _ hpo)
      cnt_zero_iff := fun v ha hi hpo => hinv.cnt_zero_iff v ha hi (hpr1_sub _ hpo)
      stage_init := hinv.stage_init }
  let body := fun (cw : Array ℕ × Array ℕ) (v : ℕ) => do
    let a ← rd F.own v 0
    let pa ← rd present1 a false
    if pa then
      let ins ← rd F.dnF v #[]
      forL ins.toList cw fun (cnt, work) w => do
        let c0 ← rd cnt w 0
        let cnt ← wr cnt w (c0 - 1)
        if c0 - 1 = 0 then
          let work ← push work w
          pure (cnt, work)
        else opn 1 (cnt, work)
    else opn 1 cw
  have hloop := forL_ind os (st.cnt, st.work) (c + 2) body
    (fun pre _ cw c1 =>
      ∃ R', Retired ⊆ R' ∧
        TTCInv F init { st1 with cnt := cw.1, work := cw.2 } Pushed R' ∧
        c1 + phiSt n F { st1 with cnt := cw.1, work := cw.2 } Pushed R' ≤
          c + 2 + phiSt n F st1 Pushed Retired + 4 * pre.length ∧
        (∀ x : Fin F.M, x ∈ Pushed → present1.getD (F.own.getD x.val 0) false = true →
          F.gid.getD x.val 0 = b.val → x.val ∉ pre → x ∉ R'))
    (⟨Retired, Finset.Subset.refl _, hinv1,
      by simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]; exact le_rfl,
      fun x _ hpo hgb _ hxR => by
      have hnp := hinv.retired_not_present x hxR (hpr1_sub _ hpo)
      rw [hgb, hb_pr] at hnp; cases hnp⟩)
    (fun pre v suf cw c1 hpre ⟨R', hRR', hinv', hcost, hnotyet⟩ => by
      have hv_os : v ∈ os := by rw [← hpre]; simp
      obtain ⟨hv_lt, hv_gid, hv_P⟩ := (hinv.occ_spec b.val b.isLt v).mp hv_os
      let vf : Fin F.M := ⟨v, hv_lt⟩
      have hv_not_pre : v ∉ pre := by
        have hnd := hos_nd; rw [← hpre] at hnd
        intro hvp; exact (List.nodup_append.mp hnd).2.2 v hvp v (List.mem_cons_self ..) rfl
      by_cases hpa : present1.getD (F.own.getD v 0) false = true
      · have hv_not_R : vf ∉ R' := hnotyet vf hv_P hpa hv_gid hv_not_pre
        have hv_init := hinv'.stage_init vf (Or.inl hv_P)
        have hv_gid_pr : present1.getD (F.gid.getD v 0) false = false := by rw [hv_gid, hpr1_get]; simp
        let inner := forL (F.dnF.getD v #[]).toList cw fun (cnt, work) w => do
          let c0 ← rd cnt w 0
          let cnt ← wr cnt w (c0 - 1)
          if c0 - 1 = 0 then
            let work ← push work w
            pure (cnt, work)
          else opn 1 (cnt, work)
        have hstep : (body cw v).run (c1 + 1) = inner.run (c1 + 4) := by
          simp only [body, run_bind, run_rd, hpa, ↓reduceIte, inner]
        rw [hstep]
        have ⟨hinn_c, hinv_new⟩ := retire_dnF_loop hF { st1 with cnt := cw.1, work := cw.2 } cw.2
          Pushed R' vf (c1 + 4)
          hinv'.present_sz hinv'.cnt_sz hinv'.Ust_sz hinv'.occ_sz
          hinv'.work_lt hinv'.work_nodup
          (fun w hw hm => by
            obtain ⟨h1, h2, h3⟩ := hinv'.work_disj w hw hm
            refine ⟨h1, fun hmR => ?_, h3⟩
            rcases Finset.mem_insert.mp hmR with heq | hmR
            · exact h1 (heq ▸ hv_P)
            · exact h2 hmR)
          hinv'.Ust_nodup hinv'.Ust_spec hinv'.occ_nodup hinv'.occ_spec
          hinv'.retired_not_present hinv'.cnt_spec
          (fun x hax hix hpx => by
            rw [hinv'.cnt_zero_iff x hax hix hpx]
            constructor
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem h))
            · rintro (h | h | h)
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · rcases Finset.mem_insert.mp h with rfl | h
                · exact Or.inr (Or.inl hv_P)
                · exact Or.inr (Or.inr h))
          hinv'.stage_init hv_not_R hv_init hpa hv_gid_pr
        have hP_union : Pushed ∪ insert vf R' = Pushed ∪ R' := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]
          constructor
          · rintro (h | rfl | h)
            · exact Or.inl h
            · exact Or.inl hv_P
            · exact Or.inr h
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
        have hdn_dec := sum_sdiff_insert R' vf hv_not_R (fun x : Fin F.M => (F.dnF.getD x.val #[]).size)
        have hphi : phiSt n F { st1 with cnt := (inner.run (c1 + 4)).1.1, work := (inner.run (c1 + 4)).1.2 }
            Pushed (insert vf R') + 4 * (F.dnF.getD v #[]).size =
            phiSt n F { st1 with cnt := cw.1, work := cw.2 } Pushed R' := by
          simp only [phiSt, hP_union]
          have : (∑ x ∈ Finset.univ \ insert vf R', (F.dnF.getD x.val #[]).size) +
              (F.dnF.getD v #[]).size = ∑ x ∈ Finset.univ \ R', (F.dnF.getD x.val #[]).size := hdn_dec
          omega
        have hinn_c' : (inner.run (c1 + 4)).2 = c1 + 4 + 4 * (F.dnF.getD v #[]).size := hinn_c
        refine ⟨insert vf R', hRR'.trans (Finset.subset_insert _ _), hinv_new,
          by simp only [List.length_append, List.length_singleton]; omega, fun x hx hpo hgx hnot hm => ?_⟩
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hnot (by simp [vf])
        · exact hnotyet x hx hpo hgx (fun h => hnot (List.mem_append_left _ h)) hm
      · have hpa_f : present1.getD (F.own.getD v 0) false = false := Bool.eq_false_iff.mpr hpa
        have hstep : (body cw v).run (c1 + 1) = (cw, c1 + 4) := by
          simp only [body, run_bind, run_rd, hpa_f, Bool.false_eq_true, ↓reduceIte, run_opn]
        rw [hstep]
        refine ⟨R', hRR', hinv', by simp only [List.length_append, List.length_singleton]; omega,
          fun x hx hpo hgx hnot => hnotyet x hx hpo hgx (fun h => hnot (List.mem_append_left _ h))⟩)
  obtain ⟨R1, hRR1, hinv_mid, hcost_mid, _⟩ := hloop
  set cw_fin := (forL os (st.cnt, st.work) body).run (c + 2)
  have hrun_rem : (ttcRemove F fuel st b.val).run c =
      (ttcSettle F fuel { st1 with cnt := cw_fin.1.1, work := cw_fin.1.2 }).run cw_fin.2 := by
    simp only [ttcRemove, run_bind, run_wr, run_rd]; rfl
  rw [hrun_rem]
  have ⟨hpr_end, hwk_end, P2, R2, hPP2, hR1R2, hinv_end, hcost_end⟩ :=
    ttcSettle_cost hF fuel hfuel { st1 with cnt := cw_fin.1.1, work := cw_fin.1.2 } Pushed R1 cw_fin.2 hinv_mid
  have hos_len : os.length = (st.occ.getD b.val #[]).size := Array.length_toList
  exact ⟨hpr_end, hwk_end, P2, R2, hPP2, hRR1.trans hR1R2, hinv_end, by omega⟩

/-! ### Part 4: `ttcCore` initialization and outer loop amortized cost -/

private def ttcPtrBody (n : ℕ) (present : Array Bool) (ptr : ℕ) : Prog (Option ℕ) := do
  if ptr < n then
    let pr ← rd present ptr false
    if pr then pure none else opn 1 (some (ptr + 1))
  else opn 1 none

private lemma ttcPtrLoop_cost (n fuel : ℕ) (present : Array Bool) (ptr0 c0 : ℕ)
    (hfuel : n < fuel) (hple : ptr0 ≤ n) :
    let res := (whileF fuel ptr0 (ttcPtrBody n present)).run c0
    res.1 ≤ n ∧ (res.1 < n → present.getD res.1 false = true) ∧
    res.2 + 3 * (n - res.1) ≤ c0 + 3 * (n - ptr0) + 2 :=
  whileF_ind
    (fun m1 ptr cp => ptr ≤ n ∧ cp + 3 * (n - ptr) ≤ c0 + 3 * (n - ptr0) ∧ m1 = n - ptr)
    (fun ptr cp => ptr ≤ n ∧ (ptr < n → present.getD ptr false = true) ∧
      cp + 3 * (n - ptr) ≤ c0 + 3 * (n - ptr0) + 2)
    (ttcPtrBody n present)
    (fun m1 ptr cp ⟨hple', hpc, hm1⟩ => by
      by_cases hlt : ptr < n
      · by_cases hpr : present.getD ptr false = true
        · have hst : (ttcPtrBody n present ptr).run (cp + 1) = (none, cp + 2) := by
            simp only [ttcPtrBody, hlt, ↓reduceIte, run_bind, run_rd, hpr, run_pure]
          rw [hst]; exact ⟨hple', fun _ => hpr, by omega⟩
        · have hprf : present.getD ptr false = false := Bool.eq_false_iff.mpr hpr
          have hst : (ttcPtrBody n present ptr).run (cp + 1) = (some (ptr + 1), cp + 3) := by
            simp only [ttcPtrBody, hlt, ↓reduceIte, run_bind, run_rd, hprf, Bool.false_eq_true, run_opn]
          rw [hst]; exact ⟨n - (ptr + 1), by omega, by omega, by omega, rfl⟩
      · have hst : (ttcPtrBody n present ptr).run (cp + 1) = (none, cp + 2) := by
          simp only [ttcPtrBody, hlt, ↓reduceIte, run_opn]
        rw [hst]; exact ⟨hple', fun h => absurd h hlt, by omega⟩)
    fuel (n - ptr0) ptr0 c0 (by omega) ⟨hple, le_rfl, rfl⟩

private def ttcStkBody (F : Flat) (present : Array Bool) (stk : Array ℕ) : Prog (Option (Array ℕ)) := do
  match stk.back? with
  | none => opn 1 none
  | some v => do
    let h ← rd F.gid v 0
    let pr ← rd present h false
    if pr then pure none
    else
      let (_, stk) ← pop stk
      pure (some stk)

private lemma ttcStkLoop_cost (F : Flat) (fuel : ℕ) (present : Array Bool) (stk0 : Array ℕ) (c0 : ℕ)
    (hfuel : stk0.size < fuel) (hstk0_nd : stk0.toList.Nodup) :
    let res := (whileF fuel stk0 (ttcStkBody F present)).run c0
    res.1.toList.Nodup ∧ (∀ v ∈ res.1.toList, v ∈ stk0.toList) ∧
    (∀ v, res.1.back? = some v → present.getD (F.gid.getD v 0) false = true) ∧
    res.2 + 4 * res.1.size ≤ c0 + 4 * stk0.size + 3 :=
  whileF_ind
    (fun m1 stk cs =>
      stk.toList.Nodup ∧ (∀ v ∈ stk.toList, v ∈ stk0.toList) ∧
      cs + 4 * stk.size ≤ c0 + 4 * stk0.size ∧ m1 = stk.size)
    (fun stk cs =>
      stk.toList.Nodup ∧ (∀ v ∈ stk.toList, v ∈ stk0.toList) ∧
      (∀ v, stk.back? = some v → present.getD (F.gid.getD v 0) false = true) ∧
      cs + 4 * stk.size ≤ c0 + 4 * stk0.size + 3)
    (ttcStkBody F present)
    (fun m1 stk cs ⟨hnd, hsub, hsc, hm1⟩ => by
      cases hb : stk.back? with
      | none =>
        have hst : (ttcStkBody F present stk).run (cs + 1) = (none, cs + 2) := by
          simp only [ttcStkBody, hb, run_opn]
        rw [hst]; exact ⟨hnd, hsub, (fun _ h => nomatch h), by omega⟩
      | some v =>
        by_cases hpr : present.getD (F.gid.getD v 0) false = true
        · have hst : (ttcStkBody F present stk).run (cs + 1) = (none, cs + 3) := by
            simp only [ttcStkBody, hb, run_bind, run_rd, hpr, ↓reduceIte, run_pure]
          rw [hst]; exact ⟨hnd, hsub, fun _ heq => (Option.some.inj heq) ▸ hpr, by omega⟩
        · have hprf : present.getD (F.gid.getD v 0) false = false := Bool.eq_false_iff.mpr hpr
          have hst : (ttcStkBody F present stk).run (cs + 1) = (some stk.pop, cs + 4) := by
            simp only [ttcStkBody, hb, run_bind, run_rd, hprf, Bool.false_eq_true, ↓reduceIte, run_pop, run_pure]
          rw [hst]
          have hlst := back?_some_toList stk v hb
          have hsz_pop : stk.pop.size + 1 = stk.size := by
            have := congrArg List.length hlst
            simp only [Array.length_toList, List.length_append, List.length_singleton] at this; omega
          refine ⟨stk.pop.size, by omega, ?_, ?_, by omega, rfl⟩
          · rw [hlst, List.nodup_append] at hnd; exact hnd.1
          · intro x hx; exact hsub x (by rw [hlst]; exact List.mem_append_left _ hx))
    fuel stk0.size stk0 c0 hfuel ⟨hstk0_nd, fun _ h => h, le_rfl, rfl⟩

private def ttcPopBody (F : Flat) (fuel next : ℕ)
    (s : Array ℕ × Array Bool × TTCSt × Bool) : Prog (Option (Array ℕ × Array Bool × TTCSt × Bool)) := do
  if s.2.2.2 then pure none
  else
    let (top, path) ← pop s.1
    match top with
    | none => pure none
    | some x => do
      let onPath ← wr s.2.1 x false
      let st ← ttcRemove F fuel s.2.2.1 x
      pure (some (path, onPath, st, x = next))

private lemma ttcPopLoop_cost {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hF : ValidFlat H I F) (initSet : Finset (Fin n)) (fuel next c0 : ℕ)
    (hfuel_M : F.M < fuel)
    (path0 : Array ℕ) (onPath0 : Array Bool) (st0 : TTCSt) (P0 R0 : Finset (Fin F.M))
    (hfuel_p : path0.size + 1 < fuel)
    (hplt : ∀ x ∈ path0.toList, x < n)
    (hpnd : path0.toList.Nodup)
    (hpal : ∀ x ∈ path0.toList, st0.present.getD x false = true)
    (hnext_in : next ∈ path0.toList)
    (hon_sz : onPath0.size = n)
    (hon_iff : ∀ x < n, onPath0.getD x false = decide (x ∈ path0.toList))
    (hwk_e : st0.work.toList = [])
    (hinv0 : TTCInv F initSet st0 P0 R0) :
    let res := (whileF fuel (path0, onPath0, st0, false) (ttcPopBody F fuel next)).run c0
    ∃ (rem : List ℕ) (P' R' : Finset (Fin F.M)),
      path0.toList = res.1.1.toList ++ rem ∧
      next ∈ rem ∧
      res.1.2.1.size = n ∧
      (∀ x < n, res.1.2.1.getD x false = decide (x ∈ res.1.1.toList)) ∧
      res.1.2.2.1.work.toList = [] ∧
      TTCInv F initSet res.1.2.2.1 P' R' ∧
      (∀ x < n, res.1.2.2.1.present.getD x false = if x ∈ rem then false else st0.present.getD x false) ∧
      res.2 + phiSt n F res.1.2.2.1 P' R' ≤ c0 + phiSt n F st0 P0 R0 + 7 * rem.length + 1 := by
  let P_pop : ℕ → (Array ℕ × Array Bool × TTCSt × Bool) → ℕ → Prop :=
    fun m2 (path, onPath, st, done) cp =>
      ∃ (rem : List ℕ) (P' R' : Finset (Fin F.M)),
        path0.toList = path.toList ++ rem ∧
        (done = true ↔ next ∈ rem) ∧
        (done = false → next ∈ path.toList) ∧
        onPath.size = n ∧
        (∀ x < n, onPath.getD x false = decide (x ∈ path.toList)) ∧
        st.work.toList = [] ∧
        TTCInv F initSet st P' R' ∧
        (∀ x < n, st.present.getD x false = if x ∈ rem then false else st0.present.getD x false) ∧
        cp + phiSt n F st P' R' ≤ c0 + phiSt n F st0 P0 R0 + 7 * rem.length ∧
        m2 = path.size + if done then 0 else 1
  let Q_pop : (Array ℕ × Array Bool × TTCSt × Bool) → ℕ → Prop :=
    fun (path, onPath, st, done) cp =>
      ∃ (rem : List ℕ) (P' R' : Finset (Fin F.M)),
        path0.toList = path.toList ++ rem ∧
        next ∈ rem ∧
        onPath.size = n ∧
        (∀ x < n, onPath.getD x false = decide (x ∈ path.toList)) ∧
        st.work.toList = [] ∧
        TTCInv F initSet st P' R' ∧
        (∀ x < n, st.present.getD x false = if x ∈ rem then false else st0.present.getD x false) ∧
        cp + phiSt n F st P' R' ≤ c0 + phiSt n F st0 P0 R0 + 7 * rem.length + 1
  exact whileF_ind P_pop Q_pop (ttcPopBody F fuel next)
    (fun m2 (path, onPath, st, done) cp
      ⟨rem, P', R', hsplit, hdone_iff, hnotdone, hon_sz', hon_iff', hwk', hinv', hpr_d, hcp, hm2⟩ => by
      by_cases hdn : done = true
      · subst hdn
        have hst : (ttcPopBody F fuel next (path, onPath, st, true)).run (cp + 1) = (none, cp + 1) := by
          simp only [ttcPopBody, ↓reduceIte, run_pure]
        rw [hst]
        exact ⟨rem, P', R', hsplit, hdone_iff.mp rfl, hon_sz', hon_iff', hwk', hinv', hpr_d, by omega⟩
      · have hdnf : done = false := Bool.eq_false_iff.mpr hdn
        subst hdnf
        have hnext_in_p : next ∈ path.toList := hnotdone rfl
        cases hpb : path.back? with
        | none => rw [(back?_none_iff path).mp hpb] at hnext_in_p; cases hnext_in_p
        | some x =>
          have hpl := back?_some_toList path x hpb
          have hx_S : x ∈ path0.toList := by rw [hsplit, hpl]; simp
          have hx_lt : x < n := hplt x hx_S
          have hx_not_rem : x ∉ rem := by
            have hnd := hpnd; rw [hsplit, hpl, List.append_assoc, List.nodup_append] at hnd
            exact (List.nodup_cons.mp hnd.2.1).1
          have hx_not_pop : x ∉ path.pop.toList := by
            have hnd := hpnd; rw [hsplit, hpl, List.nodup_append] at hnd
            intro h; exact (List.nodup_append.mp hnd.1).2.2 x h x (List.mem_cons_self ..) rfl
          have hx_pr : st.present.getD x false = true := by
            rw [hpr_d x hx_lt, if_neg hx_not_rem]; exact hpal x hx_S
          have ⟨hpr_rem, hwk_rem, P'', R'', _, _, hinv'', hc_rem⟩ :=
            ttcRemove_cost hF fuel hfuel_M st P' R' ⟨x, hx_lt⟩ (cp + 3) hinv' hwk' hx_pr
          obtain ⟨st_rem, c_rem, hrem_eq⟩ : ∃ a b, (ttcRemove F fuel st x).run (cp + 3) = (a, b) := ⟨_, _, rfl⟩
          rw [hrem_eq] at hpr_rem hwk_rem hinv'' hc_rem; dsimp only at hpr_rem hwk_rem hinv'' hc_rem
          have hst : (ttcPopBody F fuel next (path, onPath, st, false)).run (cp + 1) =
              (some (path.pop, onPath.setIfInBounds x false, st_rem, decide (x = next)), c_rem) := by
            have hc3 : cp + 1 + 1 + 1 = cp + 3 := by omega
            simp only [ttcPopBody, Bool.false_eq_true, ↓reduceIte, run_bind, run_pop, hpb,
              run_wr, hc3, hrem_eq, run_pure]
          rw [hst]
          have hsz_pop : path.pop.size + 1 = path.size := by
            have := congrArg List.length hpl
            simp only [Array.length_toList, List.length_append, List.length_singleton] at this; omega
          refine ⟨path.pop.size + if decide (x = next) then 0 else 1,
            by by_cases hxn : x = next <;> simp [hxn, hm2] <;> omega,
            x :: rem, P'', R'',
            by rw [hsplit, hpl]; simp [List.append_assoc],
            ?_, ?_, by simp [hon_sz'], ?_, hwk_rem, hinv'', ?_,
            by simp only [List.length_cons]; omega, rfl⟩
          · by_cases hxn : x = next
            · subst hxn; simp
            · have : next ∉ rem := fun hm => by have := hdone_iff.mpr hm; cases this
              simp [hxn, Ne.symm hxn, this]
          · intro hdec
            have hxn : x ≠ next := of_decide_eq_false hdec
            rw [hpl, List.mem_append, List.mem_singleton] at hnext_in_p
            rcases hnext_in_p with h | h
            · exact h
            · exact absurd h.symm hxn
          · intro y hy; rw [getD_setIfInBounds]
            by_cases hyx : y = x
            · rw [hyx]; simp only [hon_sz', hx_lt, and_self, ↓reduceIte]; exact (decide_eq_false hx_not_pop).symm
            · simp only [hyx, false_and, ↓reduceIte, hon_iff' y hy, hpl,
                List.mem_append, List.mem_singleton, or_false]
          · intro y hy; rw [hpr_rem, getD_setIfInBounds]
            by_cases hyx : y = x
            · rw [hyx]; simp only [hinv'.present_sz, hx_lt, and_self, ↓reduceIte, List.mem_cons, true_or]
            · simp only [hyx, false_and, ↓reduceIte, List.mem_cons, false_or]; exact hpr_d y hy)
    fuel (path0.size + 1) (path0, onPath0, st0, false) c0 hfuel_p
    (⟨[], P0, R0, by simp, by simp, fun _ => hnext_in, hon_sz, hon_iff, hwk_e, hinv0,
      fun _ _ => rfl, by simp, rfl⟩)

private def ttcOuterBody (n : ℕ) (F : Flat) (fuel : ℕ) (S : TTCPath) : Prog (Option TTCPath) := do
  match S.path.back? with
  | none => do
    let ptr ← whileF fuel S.ptr (ttcPtrBody n S.st.present)
    if ptr < n then
      let path ← push S.path ptr
      let onPath ← wr S.onPath ptr true
      pure (some { S with path := path, onPath := onPath, ptr := ptr })
    else pure none
  | some cur => do
    tick 1
    let stk0 ← rd S.st.Ust cur #[]
    let stk ← whileF fuel stk0 (ttcStkBody F S.st.present)
    let Ust ← wr S.st.Ust cur stk
    let S := { S with st := { S.st with Ust := Ust } }
    match stk.back? with
    | none => pure none
    | some v => do
      let next ← rd F.gid v 0
      let nxt ← wr S.nxt cur next
      let onp ← rd S.onPath next false
      if onp then
        let (path, onPath, st, _) ← whileF fuel (S.path, S.onPath, S.st, false) (ttcPopBody F fuel next)
        pure (some { S with path := path, onPath := onPath, st := st, nxt := nxt })
      else
        let path ← push S.path next
        let onPath ← wr S.onPath next true
        pure (some { S with path := path, onPath := onPath, nxt := nxt })

/-- Full amortized cost bound for `ttcCore`. -/
lemma ttcCore_cost {n : ℕ} {H : Market (Fin n)} {I : HassePres n} {F : Flat}
    (hI : Represents I H) (hF : ValidFlat H I F) (inW : Array Bool) (hinW_sz : inW.size = n) (c : ℕ) :
    ((ttcCore n F (fuelOf I) inW).run c).2 ≤ c + 76 * I.size + 7 := by
  set E := ∑ v : Fin F.M, (F.upF.getD v.val #[]).size
  have hME : F.M + E = I.size := hF.size_eq
  have hnM : n ≤ F.M := hF.n_le_M hI
  have hfuel_M : F.M < fuelOf I := by simp only [fuelOf]; omega
  have hfuel_outer : 2 * n + 1 < fuelOf I := by simp only [fuelOf]; omega
  -- Initial `phiSt` at `st0`: `15 * M + 4 * E`
  let st0 : TTCSt :=
    { present := inW, cnt := Array.replicate F.M 0, Ust := Array.replicate n #[],
      occ := Array.replicate n #[], work := #[] }
  have hphi0 : phiSt n F st0 ∅ ∅ = 15 * F.M + 4 * E := by
    simp only [phiSt, st0, Finset.union_empty, Finset.card_empty, Nat.sub_zero, Finset.sdiff_empty]
    have hU0 : ∑ a : Fin n, ((Array.replicate n (#[] : Array ℕ)).getD a.val #[]).size = 0 := by
      simp [getD_replicate]
    have hO0 : ∑ b ∈ Finset.univ.filter (fun b : Fin n => inW.getD b.val false = true),
        ((Array.replicate n (#[] : Array ℕ)).getD b.val #[]).size = 0 := by
      simp [getD_replicate]
    rw [hU0, hO0, hF.dnF_sum_eq]
    omega
  -- Init loop
  let c_init0 := c + F.M + n + n
  let initBody := fun (st : TTCSt) (a : ℕ) => do
    let w ← rd inW a false
    if w then
      let o ← rd F.off a 0
      let o' ← rd F.off (a + 1) 0
      let st ← forL (List.range (o' - o)) st fun st i => do
        let outs ← rd F.upF (o + i) #[]
        let k ← lengthP outs.toList
        let cnt ← wr st.cnt (o + i) k
        if k = 0 then
          let work ← push st.work (o + i)
          pure { st with cnt := cnt, work := work }
        else opn 1 { st with cnt := cnt }
      ttcSettle F (fuelOf I) st
    else opn 1 st
  have hInit := forL_ind (List.range n) st0 c_init0 initBody
    (fun pre _ st c1 =>
      st.present = inW ∧ st.work.toList = [] ∧
      ∃ P R, TTCInv F (Finset.univ.filter (fun x : Fin n => x.val < pre.length ∧ inW.getD x.val false = true)) st P R ∧
        c1 + phiSt n F st P R ≤
          c_init0 + phiSt n F st0 ∅ ∅ + 6 * pre.length + 4 * F.off.getD pre.length 0 +
          2 * (∑ v ∈ Finset.range (F.off.getD pre.length 0), (F.upF.getD v #[]).size))
    (⟨rfl, rfl, ∅, ∅,
      { present_sz := hinW_sz, cnt_sz := by simp [st0], Ust_sz := by simp [st0], occ_sz := by simp [st0],
        work_lt := fun _ h => by simp [st0] at h, work_nodup := by simp [st0],
        work_disj := fun _ _ h => by simp [st0] at h,
        Ust_nodup := fun a ha => by simp [st0, getD_replicate, ha],
        Ust_spec := fun a ha v hv => by simp [st0, getD_replicate, ha] at hv,
        occ_nodup := fun b hb => by simp [st0, getD_replicate, hb],
        occ_spec := fun b hb v => by simp [st0, getD_replicate, hb],
        retired_not_present := fun _ h => by simp at h,
        cnt_spec := fun _ _ hi => by simp at hi,
        cnt_zero_iff := fun _ _ hi => by simp at hi,
        stage_init := fun _ h => by simp at h },
      by simp [hF.off_zero]⟩)
    (fun pre a suf st c1 hpre ⟨hpr_eq, hwk_e, P, R, hinv, hcost⟩ => by
      have ha_eq : a = pre.length := by
        have hlt : pre.length < n := by have := congrArg List.length hpre; simp at this; omega
        have h1 : (pre ++ a :: suf)[pre.length]'(by simp) = a := by simp
        have h2 : (List.range n)[pre.length]'(by simp [hlt]) = pre.length := by simp
        have heq : (pre ++ a :: suf)[pre.length]'(by simp) = (List.range n)[pre.length]'(by simp [hlt]) := by congr 1
        rw [h1, h2] at heq; exact heq
      have ha_lt : a < n := by have := congrArg List.length hpre; simp at this; omega
      let af : Fin n := ⟨a, ha_lt⟩
      let init_old := Finset.univ.filter (fun x : Fin n => x.val < pre.length ∧ inW.getD x.val false = true)
      let init_new := Finset.univ.filter (fun x : Fin n => x.val < (pre ++ [a]).length ∧ inW.getD x.val false = true)
      set o := F.off.getD a 0
      set o' := F.off.getD (a + 1) 0
      have hoff_st : o' = o + (I.verts af).length := hF.off_step af
      have hrange_split : ∑ v ∈ Finset.range o', (F.upF.getD v #[]).size =
          (∑ v ∈ Finset.range o, (F.upF.getD v #[]).size) +
          ∑ i ∈ Finset.range (o' - o), (F.upF.getD (o + i) #[]).size := by
        have ho_le : o ≤ o' := by omega
        rw [← Nat.add_sub_of_le ho_le, Finset.sum_range_add]
        simp [Nat.add_sub_cancel_left]
      by_cases hwa : inW.getD a false = true
      · have hinit_eq : init_new = insert af init_old := by
          ext x; simp only [init_new, init_old, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_univ, true_and, List.length_append, List.length_singleton, Fin.ext_iff, af]
          constructor
          · rintro ⟨hlt, hxw⟩
            by_cases hxa : x.val = a
            · exact Or.inl hxa
            · exact Or.inr ⟨by omega, hxw⟩
          · rintro (rfl | ⟨hlt, hxw⟩)
            · exact ⟨by omega, hwa⟩
            · exact ⟨by omega, hxw⟩
        have ho_end : o + (I.verts af).length ≤ F.M := by
          have h2 := hF.off_mono (a + 1) n ha_lt le_rfl; rw [hF.off_end] at h2; omega
        let f_in := fun (s : TTCSt) (i : ℕ) => do
          let outs ← rd F.upF (o + i) #[]
          let k ← lengthP outs.toList
          let cnt ← wr s.cnt (o + i) k
          if k = 0 then
            let work ← push s.work (o + i)
            pure { s with cnt := cnt, work := work }
          else opn 1 { s with cnt := cnt }
        have hinner := forL_ind (List.range (o' - o)) st (c1 + 4) f_in
          (fun pi _ s c2 =>
            s.present = inW ∧ s.cnt.size = F.M ∧ s.Ust = st.Ust ∧ s.occ = st.occ ∧
            c2 = c1 + 4 + 4 * pi.length + 2 * (∑ i ∈ Finset.range pi.length, (F.upF.getD (o + i) #[]).size) ∧
            (∀ v ∈ s.work.toList, ∃ k < pi.length, v = o + k) ∧
            s.work.toList.Nodup ∧
            (∀ k (hk : k < pi.length),
              s.cnt.getD (o + k) 0 = (F.upF.getD (o + k) #[]).toList.length ∧
              (s.cnt.getD (o + k) 0 = 0 ↔ o + k ∈ s.work.toList)) ∧
            (∀ v : Fin F.M, F.own.getD v.val 0 ≠ a → s.cnt.getD v.val 0 = st.cnt.getD v.val 0))
          (⟨hpr_eq, hinv.cnt_sz, rfl, rfl, by simp, (fun v hv => by rw [hwk_e] at hv; cases hv),
            (by rw [hwk_e]; exact List.nodup_nil), (fun _ hk => by simp at hk), fun _ _ => rfl⟩)
          (fun pi i si_suf s c2 hpi ⟨hspr, hcsz, hUeq, hoeq, hc2, hwk_in, hwk_nd, hdone_i, hother⟩ => by
            have hi_eq : i = pi.length := by
              have hlt : pi.length < o' - o := by have := congrArg List.length hpi; simp at this; omega
              have h1 : (pi ++ i :: si_suf)[pi.length]'(by simp) = i := by simp
              have h2 : (List.range (o' - o))[pi.length]'(by simp [hlt]) = pi.length := by simp
              have heq : (pi ++ i :: si_suf)[pi.length]'(by simp) = (List.range (o' - o))[pi.length]'(by simp [hlt]) := by congr 1
              rw [h1, h2] at heq; exact heq
            have hi_lt : i < (I.verts af).length := by have := congrArg List.length hpi; simp at this; omega
            have hoi_lt : o + i < F.M := by omega
            have hoi_own : F.own.getD (o + i) 0 = a := (hF.node_spec af i hi_lt).2.1
            set k := (F.upF.getD (o + i) #[]).toList.length
            have hk_sz : k = (F.upF.getD (o + i) #[]).size := Array.length_toList
            have hstep_i : (f_in s i).run (c2 + 1) =
                (if k = 0 then { s with cnt := s.cnt.setIfInBounds (o + i) k, work := s.work.push (o + i) }
                 else { s with cnt := s.cnt.setIfInBounds (o + i) k }, c2 + 4 + 2 * k) := by
              by_cases hk0 : k = 0
              · simp only [f_in, run_bind, run_rd, lengthP_run, run_wr, run_push, run_pure, hk0, ↓reduceIte, k]
              · simp only [f_in, run_bind, run_rd, lengthP_run, run_wr, run_opn, hk0, ↓reduceIte, k]
                exact Prod.ext rfl (by omega)
            rw [hstep_i]
            have hnot_wk : o + i ∉ s.work.toList := fun hm => by
              obtain ⟨k0, hk0, heq⟩ := hwk_in (o + i) hm; omega
            have hc_next : c2 + 4 + 2 * k = c1 + 4 + 4 * (pi ++ [i]).length +
                2 * (∑ j ∈ Finset.range (pi ++ [i]).length, (F.upF.getD (o + j) #[]).size) := by
              rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
              have hterm : (F.upF.getD (o + pi.length) #[]).size = k := by rw [← hi_eq, hk_sz]
              omega
            by_cases hk0 : k = 0
            · rw [if_pos hk0]
              refine ⟨hspr, by simp [hcsz], hUeq, hoeq, hc_next, ?_, ?_, ?_, ?_⟩
              · intro v hv
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hv
                rcases hv with hv | rfl
                · obtain ⟨k0, hk0', rfl⟩ := hwk_in v hv; exact ⟨k0, by simp; omega, rfl⟩
                · exact ⟨i, by simp [hi_eq], rfl⟩
              · rw [Array.toList_push, List.nodup_append]
                exact ⟨hwk_nd, List.nodup_singleton _, fun x hx y hy hxy => by
                  simp at hy; subst hy; subst hxy; exact hnot_wk hx⟩
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                rw [getD_setIfInBounds]
                by_cases hji : j = i
                · rw [hji]
                  simp only [true_and, hcsz, hoi_lt, ↓reduceIte, Array.toList_push,
                    List.mem_append, List.mem_singleton, or_true]
                  exact ⟨rfl, iff_true_intro hk0⟩
                · have hjlt : j < pi.length := by omega
                  have hne : o + j ≠ o + i := by omega
                  simp only [hne, false_and, ↓reduceIte, Array.toList_push, List.mem_append,
                    List.mem_singleton, or_false]
                  exact hdone_i j hjlt
              · intro v hv_own
                rw [getD_setIfInBounds]
                have hne : v.val ≠ o + i := fun h => hv_own (h ▸ hoi_own)
                simp only [hne, false_and, ↓reduceIte]; exact hother v hv_own
            · rw [if_neg hk0]
              refine ⟨hspr, by simp [hcsz], hUeq, hoeq, hc_next, ?_, hwk_nd, ?_, ?_⟩
              · intro v hv; obtain ⟨k0, hk0', rfl⟩ := hwk_in v hv; exact ⟨k0, by simp; omega, rfl⟩
              · intro j hj
                simp only [List.length_append, List.length_singleton] at hj
                rw [getD_setIfInBounds]
                by_cases hji : j = i
                · rw [hji]
                  simp only [true_and, hcsz, hoi_lt, ↓reduceIte]
                  exact ⟨rfl, iff_of_false hk0 hnot_wk⟩
                · have hjlt : j < pi.length := by omega
                  have hne : o + j ≠ o + i := by omega
                  simp only [hne, false_and, ↓reduceIte]; exact hdone_i j hjlt
              · intro v hv_own
                rw [getD_setIfInBounds]
                have hne : v.val ≠ o + i := fun h => hv_own (h ▸ hoi_own)
                simp only [hne, false_and, ↓reduceIte]; exact hother v hv_own)
        set res_in := (forL (List.range (o' - o)) st f_in).run (c1 + 4)
        obtain ⟨hspr, hcsz, hUeq, hoeq, hc_in, hwk_in, hwk_nd, hdone_all, hother⟩ := hinner
        have hno_PR_a : ∀ v : Fin F.M, F.own.getD v.val 0 = a → v ∉ P ∧ v ∉ R := by
          intro v hown
          constructor <;> intro hm <;>
          · obtain ⟨ha', hmem⟩ := hinv.stage_init v (by tauto)
            simp only [init_old, Finset.mem_filter, Finset.mem_univ, true_and] at hmem; omega
        have hinv_mid : TTCInv F init_new res_in.1 P R := by
          rw [hinit_eq]
          refine
            { present_sz := hspr ▸ hinW_sz, cnt_sz := hcsz,
              Ust_sz := hUeq ▸ hinv.Ust_sz, occ_sz := hoeq ▸ hinv.occ_sz,
              work_lt := fun v hv => by
                obtain ⟨k, hk, rfl⟩ := hwk_in v hv; simp at hk; omega
              work_nodup := hwk_nd,
              work_disj := fun v hv hmem => by
                obtain ⟨k, hk, rfl⟩ := hwk_in v hmem; simp at hk
                have hown : F.own.getD (o + k) 0 = a := (hF.node_spec af k (by omega)).2.1
                have ⟨h1, h2⟩ := hno_PR_a ⟨o + k, hv⟩ hown
                refine ⟨h1, h2, hown ▸ ha_lt, ?_, by rw [hspr, hown]; exact hwa⟩
                convert Finset.mem_insert_self af init_old using 1; exact Fin.ext hown
              Ust_nodup := hUeq ▸ hinv.Ust_nodup, Ust_spec := hUeq ▸ hinv.Ust_spec,
              occ_nodup := hoeq ▸ hinv.occ_nodup, occ_spec := hoeq ▸ hinv.occ_spec,
              retired_not_present := fun v hv h1 => by
                rw [hspr, ← hpr_eq]; exact hinv.retired_not_present v hv (by rw [hpr_eq, ← hspr]; exact h1)
              cnt_spec := fun v hav hinitv hprv => by
                by_cases hown : F.own.getD v.val 0 = a
                · obtain ⟨a', i, hi, hv_eq⟩ := hF.node_decompose v.val v.isLt
                  have ⟨_, ho', _⟩ := hF.node_spec a' i hi
                  have : a' = af := Fin.ext (by rw [← ho', ← hv_eq, hown])
                  subst this
                  rw [hv_eq, (hdone_all i (by simp; omega)).1]
                  congr 1; symm; rw [List.filter_eq_self]
                  intro w hw; simp only [decide_eq_true_eq]
                  rintro ⟨hw_lt, hwR⟩
                  exact (hno_PR_a ⟨w, hw_lt⟩ ((hF.upF_lt_and_own (hv_eq ▸ v.isLt) hw).2.trans (hv_eq ▸ hown))).2 hwR
                · have hio : ⟨F.own.getD v.val 0, hav⟩ ∈ init_old := by
                    rcases Finset.mem_insert.mp hinitv with heq | hm
                    · exact absurd (congrArg Fin.val heq) hown
                    · exact hm
                  rw [hother v hown]; exact hinv.cnt_spec v hav hio (by rw [hpr_eq, ← hspr]; exact hprv)
              cnt_zero_iff := fun v hav hinitv hprv => by
                by_cases hown : F.own.getD v.val 0 = a
                · obtain ⟨a', i, hi, hv_eq⟩ := hF.node_decompose v.val v.isLt
                  have ⟨_, ho', _⟩ := hF.node_spec a' i hi
                  have : a' = af := Fin.ext (by rw [← ho', ← hv_eq, hown])
                  subst this
                  have ⟨h1, h2⟩ := hno_PR_a v hown
                  have hdone_i := (hdone_all i (by simp; omega)).2
                  change v.val = o + i at hv_eq
                  rw [← hv_eq] at hdone_i
                  rw [hdone_i]; simp [h1, h2]
                · have hio : ⟨F.own.getD v.val 0, hav⟩ ∈ init_old := by
                    rcases Finset.mem_insert.mp hinitv with heq | hm
                    · exact absurd (congrArg Fin.val heq) hown
                    · exact hm
                  have hnot_wk : v.val ∉ res_in.1.work.toList := fun hm => by
                    obtain ⟨k, hk, hv_eq⟩ := hwk_in v.val hm; simp at hk
                    exact hown (hv_eq ▸ (hF.node_spec af k (by omega)).2.1)
                  rw [hother v hown, hinv.cnt_zero_iff v hav hio (by rw [hpr_eq, ← hspr]; exact hprv), hwk_e]
                  simp [hnot_wk]
              stage_init := fun v hv => by
                obtain ⟨hav, hmem⟩ := hinv.stage_init v hv
                exact ⟨hav, Finset.mem_insert_of_mem hmem⟩ }
        have hstep_run : (initBody st a).run (c1 + 1) = (ttcSettle F (fuelOf I) res_in.1).run res_in.2 := by
          simp only [initBody, run_bind, run_rd, hwa, ↓reduceIte]; rfl
        rw [hstep_run]
        have ⟨hpr_end, hwk_end, P', R', _, _, hinv_end, hcost_end⟩ :=
          ttcSettle_cost hF (fuelOf I) hfuel_M res_in.1 P R res_in.2 hinv_mid
        have hphi_mid : phiSt n F res_in.1 P R = phiSt n F st P R := by
          simp only [phiSt, hspr, hpr_eq, hUeq, hoeq]
        refine ⟨hpr_end.trans hspr, hwk_end, P', R', hinv_end, ?_⟩
        simp only [List.length_range] at hc_in
        simp only [List.length_append, List.length_singleton, ← ha_eq]
        change _ ≤ c_init0 + phiSt n F st0 ∅ ∅ + 6 * (a + 1) + 4 * o' +
          2 * (∑ v ∈ Finset.range o', (F.upF.getD v #[]).size)
        rw [hrange_split]
        have hcost' : c1 + phiSt n F st P R ≤ c_init0 + phiSt n F st0 ∅ ∅ + 6 * a + 4 * o +
            2 * (∑ v ∈ Finset.range o, (F.upF.getD v #[]).size) := by rw [← ha_eq] at hcost; exact hcost
        omega
      · have hwaf : inW.getD a false = false := Bool.eq_false_iff.mpr hwa
        have hinit_eq : init_new = init_old := by
          ext x; simp only [init_new, init_old, Finset.mem_filter, Finset.mem_univ, true_and,
            List.length_append, List.length_singleton]
          constructor
          · rintro ⟨hlt, hxw⟩
            refine ⟨?_, hxw⟩
            by_cases hxa : x.val = a
            · rw [hxa, hwaf] at hxw; cases hxw
            · omega
          · rintro ⟨hlt, hxw⟩; exact ⟨by omega, hxw⟩
        have hstep_run : (initBody st a).run (c1 + 1) = (st, c1 + 3) := by
          simp only [initBody, run_bind, run_rd, hwaf, Bool.false_eq_true, ↓reduceIte, run_opn]
        rw [hstep_run]
        change st.present = inW ∧ st.work.toList = [] ∧
          ∃ P R, TTCInv F init_new st P R ∧
            c1 + 3 + phiSt n F st P R ≤
              c_init0 + phiSt n F st0 ∅ ∅ + 6 * (pre ++ [a]).length + 4 * F.off.getD (pre ++ [a]).length 0 +
              2 * (∑ v ∈ Finset.range (F.off.getD (pre ++ [a]).length 0), (F.upF.getD v #[]).size)
        rw [hinit_eq]
        refine ⟨hpr_eq, hwk_e, P, R, hinv, ?_⟩
        simp only [List.length_append, List.length_singleton, ← ha_eq]
        change _ ≤ c_init0 + phiSt n F st0 ∅ ∅ + 6 * (a + 1) + 4 * o' +
          2 * (∑ v ∈ Finset.range o', (F.upF.getD v #[]).size)
        rw [hrange_split]
        have hcost' : c1 + phiSt n F st P R ≤ c_init0 + phiSt n F st0 ∅ ∅ + 6 * a + 4 * o +
            2 * (∑ v ∈ Finset.range o, (F.upF.getD v #[]).size) := by rw [← ha_eq] at hcost; exact hcost
        omega)
  set res_init := (forL (List.range n) st0 initBody).run c_init0
  obtain ⟨_, hwk_init, P0, R0, hinv0, hcost0⟩ := hInit
  have hsum_range_M : ∑ v ∈ Finset.range F.M, (F.upF.getD v #[]).size = E := by
    rw [← Fin.sum_univ_eq_sum_range (fun v => (F.upF.getD v #[]).size) F.M]
  have hcost0' : res_init.2 + phiSt n F res_init.1 P0 R0 ≤ c_init0 + 6 * n + 19 * F.M + 6 * E := by
    simp only [List.length_range, hF.off_end, hsum_range_M, hphi0] at hcost0
    omega
  -- Outer `whileF` loop
  let S0 : TTCPath :=
    { st := res_init.1, path := #[], onPath := Array.replicate n false,
      nxt := Array.replicate n 0, ptr := 0 }
  let c_out0 := res_init.2 + n + n
  let phiOut : TTCPath → Finset (Fin F.M) → Finset (Fin F.M) → ℕ := fun S P R =>
    phiSt n F S.st P R + 3 * (n - S.ptr) + 20 * (2 * aliveCount n S.st - S.path.size)
  let B_out := c_out0 + phiOut S0 P0 R0
  have hpath_le_alive : ∀ S : TTCPath,
      (∀ x ∈ S.path.toList, x < n) → S.path.toList.Nodup →
      (∀ x ∈ S.path.toList, S.st.present.getD x false = true) →
      S.path.size ≤ aliveCount n S.st := by
    intro S hlt hnd hal
    let fp : Finset (Fin n) := (S.path.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) hlt).toFinset
    have hsub : fp ⊆ Finset.univ.filter (fun a : Fin n => S.st.present.getD a.val false = true) := by
      intro a ha; simp only [fp, List.mem_toFinset, List.mem_pmap] at ha
      obtain ⟨x, hx, hxa⟩ := ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa ▸ hal x hx⟩
    have hcard : fp.card = S.path.size := by
      have hndp : (S.path.toList.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) hlt).Nodup :=
        List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hnd
      rw [List.toFinset_card_of_nodup hndp, List.length_pmap, Array.length_toList]
    exact hcard ▸ Finset.card_le_card hsub
  let initSet := Finset.univ.filter (fun x : Fin n => x.val < (List.range n).length ∧ inW.getD x.val false = true)
  let P_out : ℕ → TTCPath → ℕ → Prop := fun m S c1 =>
    S.onPath.size = n ∧ S.ptr ≤ n ∧
    (∀ x ∈ S.path.toList, x < n) ∧ S.path.toList.Nodup ∧
    (∀ x ∈ S.path.toList, S.st.present.getD x false = true) ∧
    (∀ x < n, S.onPath.getD x false = decide (x ∈ S.path.toList)) ∧
    S.st.work.toList = [] ∧
    ∃ P R, TTCInv F initSet S.st P R ∧ c1 + phiOut S P R ≤ B_out ∧
      m = 2 * aliveCount n S.st - S.path.size
  let Q_out : TTCPath → ℕ → Prop := fun _ c1 => c1 ≤ B_out + 7
  have hOuter := whileF_ind P_out Q_out (ttcOuterBody n F (fuelOf I))
    (fun m S c1 ⟨hon_sz, hptr_le, hplt, hpnd, hpal, hon_iff, hwk_e, P, R, hinv, hcost, hm⟩ => by
      have hpa_le := hpath_le_alive S hplt hpnd hpal
      cases hback : S.path.back? with
      | none =>
        have hpath_e : S.path.toList = [] := (back?_none_iff S.path).mp hback
        have hptr := ttcPtrLoop_cost n (fuelOf I) S.st.present S.ptr (c1 + 1) (by omega) hptr_le
        obtain ⟨ptr1, c_ptr, hptr_eq⟩ : ∃ a b,
            (whileF (fuelOf I) S.ptr (ttcPtrBody n S.st.present)).run (c1 + 1) = (a, b) := ⟨_, _, rfl⟩
        rw [hptr_eq] at hptr; dsimp only at hptr
        obtain ⟨hptr_le', hptr_hit, hptr_c⟩ := hptr
        by_cases hlt : ptr1 < n
        · have hpr_ptr : S.st.present.getD ptr1 false = true := hptr_hit hlt
          have hstep : (ttcOuterBody n F (fuelOf I) S).run (c1 + 1) =
              (some { S with path := S.path.push ptr1,
                             onPath := S.onPath.setIfInBounds ptr1 true, ptr := ptr1 },
               c_ptr + 2) := by
            simp only [ttcOuterBody, hback, run_bind, hptr_eq, hlt, ↓reduceIte, run_push, run_wr, run_pure]
          rw [hstep]
          have hal_pos : 0 < aliveCount n S.st :=
            Finset.card_pos.mpr ⟨⟨ptr1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr_ptr⟩⟩
          have hsz0 : S.path.size = 0 := by rw [← Array.length_toList, hpath_e]; rfl
          refine ⟨2 * aliveCount n S.st - (S.path.push ptr1).size, by simp [hsz0]; omega,
            by simp [hon_sz], hptr_le',
            fun x hx => by rw [Array.toList_push, hpath_e] at hx; simp at hx; omega,
            by rw [Array.toList_push, hpath_e]; simp,
            fun x hx => by rw [Array.toList_push, hpath_e] at hx; simp at hx; rw [hx]; exact hpr_ptr,
            fun x hx => by rw [getD_setIfInBounds, Array.toList_push, hpath_e]; simp [hon_sz, hlt, hon_iff x hx, hpath_e],
            hwk_e, P, R, hinv, ?_, rfl⟩
          simp only [phiOut, Array.size_push, hsz0] at hcost ⊢
          omega
        · have hstep : (ttcOuterBody n F (fuelOf I) S).run (c1 + 1) = (none, c_ptr) := by
            simp only [ttcOuterBody, hback, run_bind, hptr_eq, hlt, ↓reduceIte, run_pure]
          rw [hstep]; simp only [phiOut] at hcost; omega
      | some cur =>
        have hplist := back?_some_toList S.path cur hback
        have hcur_mem : cur ∈ S.path.toList := by rw [hplist]; simp
        have hcur_lt : cur < n := hplt cur hcur_mem
        let stk0 := S.st.Ust.getD cur #[]
        have hstk0_nd : stk0.toList.Nodup := hinv.Ust_nodup cur hcur_lt
        have hstk0_sz : stk0.size ≤ F.M := by
          have hsub : (stk0.toList.pmap (fun v hv => (⟨v, hv⟩ : Fin F.M))
              (fun v hv => (hinv.Ust_spec cur hcur_lt v hv).1)).toFinset ⊆ Finset.univ := Finset.subset_univ _
          have hndp : (stk0.toList.pmap (fun v hv => (⟨v, hv⟩ : Fin F.M))
              (fun v hv => (hinv.Ust_spec cur hcur_lt v hv).1)).Nodup :=
            List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hstk0_nd
          have hcard := Finset.card_le_card hsub
          rw [List.toFinset_card_of_nodup hndp, List.length_pmap, Array.length_toList] at hcard
          simpa using hcard
        have hstk := ttcStkLoop_cost F (fuelOf I) S.st.present stk0 (c1 + 3) (by omega) hstk0_nd
        obtain ⟨stk1, c_stk, hstk_eq⟩ : ∃ a b,
            (whileF (fuelOf I) stk0 (ttcStkBody F S.st.present)).run (c1 + 3) = (a, b) := ⟨_, _, rfl⟩
        rw [hstk_eq] at hstk; dsimp only at hstk
        obtain ⟨hstk_nd, hstk_sub, hstk_top_pr, hstk_c⟩ := hstk
        let st_u : TTCSt := { S.st with Ust := S.st.Ust.setIfInBounds cur stk1 }
        have hinv_u : TTCInv F initSet st_u P R :=
          { present_sz := hinv.present_sz, cnt_sz := hinv.cnt_sz,
            Ust_sz := by simp [st_u, hinv.Ust_sz], occ_sz := hinv.occ_sz,
            work_lt := hinv.work_lt, work_nodup := hinv.work_nodup, work_disj := hinv.work_disj,
            Ust_nodup := fun a ha => by
              simp only [st_u, getD_setIfInBounds]
              by_cases heq : a = cur
              · rw [heq]; simp only [true_and, hinv.Ust_sz, hcur_lt, ↓reduceIte]; exact hstk_nd
              · simp only [heq, false_and, ↓reduceIte]; exact hinv.Ust_nodup a ha
            Ust_spec := fun a ha v hv => by
              simp only [st_u, getD_setIfInBounds] at hv
              by_cases heq : a = cur
              · rw [heq] at hv ⊢; simp only [true_and, hinv.Ust_sz, hcur_lt, ↓reduceIte] at hv
                exact hinv.Ust_spec cur hcur_lt v (hstk_sub v hv)
              · simp only [heq, false_and, ↓reduceIte] at hv; exact hinv.Ust_spec a ha v hv
            occ_nodup := hinv.occ_nodup, occ_spec := hinv.occ_spec,
            retired_not_present := hinv.retired_not_present,
            cnt_spec := hinv.cnt_spec, cnt_zero_iff := hinv.cnt_zero_iff, stage_init := hinv.stage_init }
        have hust_eq := sum_fin_setIfInBounds S.st.Ust hinv.Ust_sz cur hcur_lt stk1
        have hphi_u : c_stk + 1 + phiSt n F st_u P R ≤ c1 + 7 + phiSt n F S.st P R := by
          simp only [phiSt, st_u]
          have : (∑ u : Fin n, ((S.st.Ust.setIfInBounds cur stk1).getD u.val #[]).size) +
              stk0.size = (∑ u : Fin n, (S.st.Ust.getD u.val #[]).size) + stk1.size := hust_eq
          omega
        cases hstk_b : stk1.back? with
        | none =>
          have hstep : (ttcOuterBody n F (fuelOf I) S).run (c1 + 1) = (none, c_stk + 1) := by
            have hc3 : c1 + 1 + 1 + 1 = c1 + 3 := by omega
            simp only [stk0] at hstk_eq
            simp only [ttcOuterBody, hback, run_bind, run_tick, run_rd, hc3, hstk_eq, run_wr, hstk_b, run_pure]
          rw [hstep]
          simp only [phiOut] at hcost
          omega
        | some v =>
          have hv_mem_stk : v ∈ stk1.toList := by rw [back?_some_toList stk1 v hstk_b]; simp
          have hv_mem0 : v ∈ stk0.toList := hstk_sub v hv_mem_stk
          have hv_lt : v < F.M := (hinv.Ust_spec cur hcur_lt v hv_mem0).1
          have hv_pr : S.st.present.getD (F.gid.getD v 0) false = true := hstk_top_pr v hstk_b
          set next := F.gid.getD v 0
          have hnext_lt : next < n := hF.gid_lt hv_lt
          by_cases honp : S.onPath.getD next false = true
          · have hnext_in_path : next ∈ S.path.toList := by
              have := hon_iff next hnext_lt; rw [honp] at this; simpa using this.symm
            have hpop := ttcPopLoop_cost hF initSet (fuelOf I) next (c_stk + 4) hfuel_M
              S.path S.onPath st_u P R
              (by
                have hal : aliveCount n S.st ≤ n := by
                  calc aliveCount n S.st ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset ..)
                    _ = n := by simp
                simp only [fuelOf]; omega)
              hplt hpnd hpal hnext_in_path hon_sz hon_iff hwk_e hinv_u
            obtain ⟨pop1, c_pop, hpop_eq⟩ : ∃ a b,
                (whileF (fuelOf I) (S.path, S.onPath, st_u, false) (ttcPopBody F (fuelOf I) next)).run (c_stk + 4) = (a, b) := ⟨_, _, rfl⟩
            rw [hpop_eq] at hpop; dsimp only at hpop
            obtain ⟨rem, P', R', hsplit, hnext_rem, hon_sz_f, hon_iff_f, hwk_f, hinv_f, hpr_d_f, hc_pop⟩ := hpop
            change ∀ x < n, pop1.2.2.1.present.getD x false = if x ∈ rem then false else S.st.present.getD x false at hpr_d_f
            have hstep : (ttcOuterBody n F (fuelOf I) S).run (c1 + 1) =
                (some { S with path := pop1.1, onPath := pop1.2.1, st := pop1.2.2.1,
                               nxt := S.nxt.setIfInBounds cur next }, c_pop) := by
              have hc3 : c1 + 1 + 1 + 1 = c1 + 3 := by omega
              have hc4 : c_stk + 1 + 1 + 1 + 1 = c_stk + 4 := by omega
              simp only [stk0] at hstk_eq
              simp only [st_u, next] at hpop_eq
              simp only [ttcOuterBody, hback, run_bind, run_tick, run_rd, hc3, hstk_eq, run_wr,
                hstk_b, honp, ↓reduceIte, hc4, hpop_eq, run_pure, st_u, next]
            rw [hstep]
            have hrem_pos : 0 < rem.length := List.length_pos_of_mem hnext_rem
            have hrem_nd : rem.Nodup := (List.nodup_append.mp (hsplit ▸ hpnd)).2.1
            have hpf_nd : pop1.1.toList.Nodup := (List.nodup_append.mp (hsplit ▸ hpnd)).1
            have hdisj_pr : ∀ x ∈ pop1.1.toList, x ∉ rem := fun x hx hxr =>
              (List.nodup_append.mp (hsplit ▸ hpnd)).2.2 x hx x hxr rfl
            have hrem_in_S : ∀ x ∈ rem, x ∈ S.path.toList := fun x hx => by rw [hsplit]; simp [hx]
            have hpf_in_S : ∀ x ∈ pop1.1.toList, x ∈ S.path.toList := fun x hx => by rw [hsplit]; simp [hx]
            have halive_eq : aliveCount n pop1.2.2.1 + rem.length = aliveCount n S.st := by
              let A_old := Finset.univ.filter (fun a : Fin n => S.st.present.getD a.val false = true)
              let A_new := Finset.univ.filter (fun a : Fin n => pop1.2.2.1.present.getD a.val false = true)
              let R_fin := (rem.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) (fun x hx => hplt x (hrem_in_S x hx))).toFinset
              have hR_card : R_fin.card = rem.length := by
                have hndp : (rem.pmap (fun x hx => (⟨x, hx⟩ : Fin n)) (fun x hx => hplt x (hrem_in_S x hx))).Nodup :=
                  List.Nodup.pmap (fun _ _ _ _ h => congrArg Fin.val h) hrem_nd
                rw [List.toFinset_card_of_nodup hndp, List.length_pmap]
              have hR_mem : ∀ a : Fin n, a ∈ R_fin ↔ a.val ∈ rem := fun a => by
                simp only [R_fin, List.mem_toFinset, List.mem_pmap]
                exact ⟨fun ⟨_, hx, hxa⟩ => hxa ▸ hx, fun ha => ⟨a.val, ha, rfl⟩⟩
              have hunion : A_new ∪ R_fin = A_old := by
                ext a; simp only [A_new, A_old, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  true_and, hR_mem, hpr_d_f a.val a.isLt]
                by_cases harem : a.val ∈ rem
                · simp [harem, hpal a.val (hrem_in_S a.val harem)]
                · simp [harem]
              have hdisj : Disjoint A_new R_fin := Finset.disjoint_left.mpr fun a haN haR => by
                simp only [A_new, Finset.mem_filter, Finset.mem_univ, true_and, hpr_d_f a.val a.isLt] at haN
                rw [hR_mem] at haR; simp [haR] at haN
              have hc := Finset.card_union_of_disjoint hdisj
              rw [hunion, hR_card] at hc; exact hc.symm
            have hpath_sz_eq : pop1.1.size + rem.length = S.path.size := by
              have := congrArg List.length hsplit
              simp only [Array.length_toList, List.length_append] at this; omega
            refine ⟨2 * aliveCount n pop1.2.2.1 - pop1.1.size, by omega,
              hon_sz_f, hptr_le, fun x hx => hplt x (hpf_in_S x hx), hpf_nd,
              fun x hx => by rw [hpr_d_f x (hplt x (hpf_in_S x hx)), if_neg (hdisj_pr x hx)]; exact hpal x (hpf_in_S x hx),
              hon_iff_f, hwk_f, P', R', hinv_f, ?_, rfl⟩
            simp only [phiOut] at hcost ⊢
            have hpf_le : pop1.1.size ≤ aliveCount n pop1.2.2.1 := by omega
            omega
          · have honpf : S.onPath.getD next false = false := Bool.eq_false_iff.mpr honp
            have hnext_not_path : next ∉ S.path.toList := by
              have := hon_iff next hnext_lt; rw [honpf] at this; simpa using this.symm
            have hstep : (ttcOuterBody n F (fuelOf I) S).run (c1 + 1) =
                (some { S with st := st_u, path := S.path.push next,
                               onPath := S.onPath.setIfInBounds next true,
                               nxt := S.nxt.setIfInBounds cur next }, c_stk + 6) := by
              have hc3 : c1 + 1 + 1 + 1 = c1 + 3 := by omega
              have hc6 : c_stk + 1 + 1 + 1 + 1 + 1 + 1 = c_stk + 6 := by omega
              simp only [stk0] at hstk_eq
              simp only [ttcOuterBody, hback, run_bind, run_tick, run_rd, hc3, hstk_eq, run_wr,
                hstk_b, honpf, Bool.false_eq_true, ↓reduceIte, run_push, run_pure, hc6, st_u, next]
            rw [hstep]
            have hnd_new : (S.path.push next).toList.Nodup := by
              rw [Array.toList_push, List.nodup_append]
              exact ⟨hpnd, List.nodup_singleton _, fun x hx y hy hxy => by
                simp at hy; subst hy; subst hxy; exact hnext_not_path hx⟩
            have hsz_lt : S.path.size < aliveCount n S.st := by
              have hle := hpath_le_alive { S with path := S.path.push next }
                (fun x hx => by
                  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hplt x hx
                  · exact hnext_lt)
                hnd_new
                (fun x hx => by
                  rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                  rcases hx with hx | rfl
                  · exact hpal x hx
                  · exact hv_pr)
              simp only [Array.size_push] at hle; omega
            refine ⟨2 * aliveCount n st_u - (S.path.push next).size,
              by have hal_eq : aliveCount n st_u = aliveCount n S.st := rfl; rw [hal_eq, Array.size_push]; omega,
              by simp [hon_sz], hptr_le,
              fun x hx => by
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact hplt x hx
                · exact hnext_lt,
              hnd_new,
              fun x hx => by
                rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
                rcases hx with hx | rfl
                · exact hpal x hx
                · exact hv_pr,
              fun x hx => by
                rw [getD_setIfInBounds, Array.toList_push]
                by_cases hxn : x = next
                · subst hxn; simp [hon_sz, hnext_lt]
                · simp [hxn, hon_iff x hx],
              hwk_e, P, R, hinv_u, ?_, rfl⟩
            simp only [phiOut, Array.size_push] at hcost ⊢
            have hal_eq : aliveCount n st_u = aliveCount n S.st := rfl
            omega)
    (fuelOf I) (2 * aliveCount n S0.st - S0.path.size) S0 c_out0
    (by
      have hle : aliveCount n S0.st ≤ n := by
        calc aliveCount n S0.st ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset ..)
          _ = n := by simp
      omega)
    (⟨by simp [S0], Nat.zero_le n, fun _ h => by simp [S0] at h, by simp [S0],
      fun _ h => by simp [S0] at h, fun x hx => by simp [S0, getD_replicate, hx],
      hwk_init, P0, R0, hinv0, le_rfl, rfl⟩)
  have hrun_core : ((ttcCore n F (fuelOf I) inW).run c).2 =
      ((whileF (fuelOf I) S0 (ttcOuterBody n F (fuelOf I))).run c_out0).2 := by
    simp only [ttcCore, run_bind, run_alloc, run_pure]; rfl
  rw [hrun_core]
  have hal0 : aliveCount n res_init.1 ≤ n := by
    calc aliveCount n res_init.1 ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset ..)
      _ = n := by simp
  have hB : B_out ≤ c + 76 * I.size := by
    simp only [B_out, phiOut, S0, c_out0, Array.size_empty, Nat.sub_zero]
    have hcost0'' : res_init.2 + phiSt n F res_init.1 P0 R0 ≤ c + F.M + n + n + 6 * n + 19 * F.M + 6 * E := hcost0'
    omega
  omega

end TTCTimeProof

theorem solution :
    ∃ C : ℕ, ∀ (n : ℕ) (H : Market (Fin n)) (I : HassePres n) (W : Finset (Fin n)),
      Represents I H →
      ((ttcProg I fun b => decide (b ∈ W)).run 0).2 ≤ C * (I.size + 1) := by
  open TTCTimeProof in
  refine ⟨100, fun n H I W hI => ?_⟩
  have hpre := preprocess_spec n H I 0 hI
  set resPre := (preprocess I).run 0
  set F := resPre.1
  have hF : ValidFlat H I F :=
    { off_size := hpre.2.2.1, gid_size := hpre.2.2.2.1, own_size := hpre.2.2.2.2.1,
      upF_size := hpre.2.2.2.2.2.1, dnF_size := hpre.2.2.2.2.2.2.1,
      off_zero := hpre.2.2.2.2.2.2.2.1, off_end := hpre.2.2.2.2.2.2.2.2.1,
      off_step := hpre.2.2.2.2.2.2.2.2.2.1, node_spec := hpre.2.2.2.2.2.2.2.2.2.2.1,
      upF_nodup := hpre.2.2.2.2.2.2.2.2.2.2.2.1, dnF_nodup := hpre.2.2.2.2.2.2.2.2.2.2.2.2.1,
      upF_mem := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.1, dnF_mem := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      dnF_lt := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, size_eq := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      dnF_sum_eq := hpre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 }
  have hpre_c : resPre.2 ≤ 20 * I.size + 1 := by simpa using hpre.2.1
  have hinW := forL_ind (List.finRange n) (Array.replicate n false) (resPre.2 + n)
    (fun inW a => wr inW a.val (decide (a ∈ W)))
    (fun pre _ arr c1 => arr.size = n ∧ c1 = resPre.2 + n + 2 * pre.length)
    ⟨by simp, by simp⟩
    (fun pre a suf arr c1 _ ⟨hsz, hc1⟩ => by
      simp only [run_wr, List.length_append, List.length_singleton]
      exact ⟨by simp [hsz], by omega⟩)
  set inWRes := (forL (List.finRange n) (Array.replicate n false) fun inW a =>
    wr inW a.val (decide (a ∈ W))).run (resPre.2 + n)
  have hinW_sz : inWRes.1.size = n := hinW.1
  have hinW_c : inWRes.2 = resPre.2 + 3 * n := by
    have := hinW.2; rw [List.length_finRange] at this; omega
  have hcore_c := ttcCore_cost hI hF inWRes.1 hinW_sz inWRes.2
  have hn_le_size : n ≤ I.size := le_trans (hF.n_le_M hI) (by have := hF.size_eq; omega)
  have hprog_c : ((ttcProg I fun b => decide (b ∈ W)).run 0).2 =
      ((ttcCore n F (fuelOf I) inWRes.1).run inWRes.2).2 + n := by
    simp only [ttcProg, readOut, run_bind, run_alloc, run_tick, run_pure]; rfl
  rw [hprog_c]
  omega
