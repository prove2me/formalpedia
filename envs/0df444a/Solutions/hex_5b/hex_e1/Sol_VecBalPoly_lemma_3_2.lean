-- Prove2me | solution 1 for VecBalPoly.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:34:47.908042+00:00
-- url     : https://prove2.me/submissions/5c0c4b10-eaf9-464c-9dc9-bc4fe6518e0a

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_ff.hex_89.Def_VecBalPoly_IsPrefixRun
import Definitions.hex_78.hex_4c.Def_VecBalPoly_Phi

section
set_option autoImplicit false

namespace VecBalPoly.Dev.Inv

open VecBalPoly Matrix
open Classical

variable {m n : ℕ}

lemma K_eq : (K : ℝ) = 16 := rfl

lemma abs_entry_le_one {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    (i : Fin m) (j : Fin n) : |A i j| ≤ 1 := by
  have h1 : A i j ^ 2 ≤ 1 :=
    le_trans (Finset.single_le_sum (f := fun i => A i j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)) (hA j)
  exact (sq_le_one_iff_abs_le_one _).1 h1

/-- Invariants valid for every state, also right after an update (before cleanup). -/
structure Pre (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Prop where
  hx : ∀ j, |st.x j| ≤ 1
  hout : ∀ j, j ∉ st.V → |st.x j| = 1
  hT : ∀ i, st.T i ⊆ st.V
  hdisj : ∀ i, Disjoint (st.T i) (st.Dom i)
  hcov : ∀ i j, A i j ≠ 0 → j ∈ st.T i ∨ j ∈ st.Dom i ∨ j ∉ st.V
  herr : ∀ i, |(∑ j, A i j * st.x j) - d A st i - ∑ j ∈ st.Dom i, A i j * st.x j|
      ≤ ∑ j ∈ st.Dom i, |A i j|
  hacc : ∀ i, st.Dom i = ∅ ∨ ∑ j ∈ st.Dom i, |A i j| + 8 * Real.sqrt (q A st i) ≤ 32

/-- Scale invariant of medium rows. -/
def Sc (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Prop :=
  ∀ i, IsMedium A st i → 0 < st.r i ∧ q A st i ≤ st.r i ^ 2 ∧ st.r i ≤ K

/-! ### Dominant-entry removal -/

abbrev Tri (n : ℕ) := Finset (Fin n) × ℝ × Finset (Fin n)

structure DR (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (E : ℝ)
    (s0 s : Tri n) : Prop where
  sub : s.1 ⊆ s0.1
  dom : s0.2.2 ⊆ s.2.2
  keep : s.2.1 + ∑ j ∈ s.1, A i j * x j = s0.2.1 + ∑ j ∈ s0.1, A i j * x j
  disj : Disjoint s.1 s.2.2
  union : s.1 ∪ s.2.2 = s0.1 ∪ s0.2.2
  err : |E - ∑ j ∈ s.2.2, A i j * x j| ≤ ∑ j ∈ s.2.2, |A i j|
  acc : s.2.2 = ∅ ∨ ∑ j ∈ s.2.2, |A i j| + 8 * Real.sqrt (∑ j ∈ s.1, A i j ^ 2) ≤ 32

lemma step_scalar (a Q : ℝ) (ha : a ^ 2 ≤ Q) (hdom : Q / 16 < a ^ 2) :
    |a| ≤ 8 * (Real.sqrt Q - Real.sqrt (Q - a ^ 2)) := by
  have hQ : 0 ≤ Q := le_trans (sq_nonneg _) ha
  set s := Real.sqrt Q with hs
  set s' := Real.sqrt (Q - a ^ 2) with hs'
  have h1 : s ^ 2 = Q := Real.sq_sqrt hQ
  have h2 : s' ^ 2 = Q - a ^ 2 := Real.sq_sqrt (by linarith)
  have h3 : 0 ≤ s' := Real.sqrt_nonneg _
  have h4 : s' ≤ s := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])
  have h0 : 0 ≤ s := Real.sqrt_nonneg _
  have ha0 : 0 < |a| := by
    rw [abs_pos]
    rintro rfl
    simp at hdom ha
    linarith
  have h5 : s ≤ 4 * |a| := by
    have : s ^ 2 ≤ (4 * |a|) ^ 2 := by
      rw [h1, mul_pow, sq_abs]; nlinarith
    exact (pow_le_pow_iff_left₀ h0 (by positivity) two_ne_zero).1 this
  have h6 : |a| * |a| = (s - s') * (s + s') := by
    rw [← sq, sq_abs]; linear_combination (-1 : ℝ) * h1 + h2
  have h7 : |a| * |a| ≤ (8 * (s - s')) * |a| := by
    rw [h6]
    have : (s - s') * (s + s') ≤ (s - s') * (8 * |a|) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  exact le_of_mul_le_mul_right h7 ha0

lemma DR_round {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) {x : Fin n → ℝ}
    (hx : ∀ j, |x j| ≤ 1) {i : Fin m} {E : ℝ} {s0 s : Tri n} (h : DR A x i E s0 s) :
    DR A x i E s0 (domRound A x i s) := by
  unfold domRound
  split_ifs with hne
  swap
  · exact h
  set j := (s.1.filter (fun j => (∑ k ∈ s.1, A i k ^ 2) / K < A i j ^ 2)).min' hne with hj
  have hjm := Finset.min'_mem _ hne
  rw [← hj, Finset.mem_filter] at hjm
  obtain ⟨hjS, hdom⟩ := hjm
  have hjD : j ∉ s.2.2 := Finset.disjoint_left.1 h.disj hjS
  dsimp only
  constructor
  · exact (Finset.erase_subset _ _).trans h.sub
  · exact h.dom.trans (Finset.subset_insert _ _)
  · rw [← h.keep, ← Finset.sum_erase_add s.1 (fun j => A i j * x j) hjS]; ring
  · rw [Finset.disjoint_insert_right]
    exact ⟨Finset.notMem_erase _ _, Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h.disj⟩
  · rw [← h.union]
    ext k
    by_cases hk : k = j
    · subst hk; simp [hjS]
    · simp [hk]
  · rw [Finset.sum_insert hjD, Finset.sum_insert hjD]
    have h1 := h.err
    have h2 : |A i j * x j| ≤ |A i j| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx j)
    have h3 := abs_sub (E - ∑ j ∈ s.2.2, A i j * x j) (A i j * x j)
    have e : E - (A i j * x j + ∑ j ∈ s.2.2, A i j * x j)
        = (E - ∑ j ∈ s.2.2, A i j * x j) - A i j * x j := by ring
    rw [e]; linarith
  · right
    rw [Finset.sum_insert hjD]
    have hsum : ∑ k ∈ s.1.erase j, A i k ^ 2 = (∑ k ∈ s.1, A i k ^ 2) - A i j ^ 2 := by
      rw [← Finset.sum_erase_add s.1 (fun k => A i k ^ 2) hjS]; ring
    rw [hsum]
    set Q := ∑ k ∈ s.1, A i k ^ 2 with hQ
    have haQ : A i j ^ 2 ≤ Q :=
      Finset.single_le_sum (f := fun k => A i k ^ 2) (fun _ _ => sq_nonneg _) hjS
    rw [K_eq] at hdom
    have hs := step_scalar (A i j) Q haQ hdom
    have hbase : ∑ j ∈ s.2.2, |A i j| + 8 * Real.sqrt Q ≤ 32 := by
      rcases h.acc with he | hh
      · rw [he, Finset.sum_empty, zero_add]
        have ha1 : A i j ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_entry_le_one hA i j)
        have : Real.sqrt Q ≤ 4 := by
          rw [Real.sqrt_le_left (by norm_num)]; linarith
        linarith
      · exact hh
    linarith

lemma DR_iter {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) {x : Fin n → ℝ}
    (hx : ∀ j, |x j| ≤ 1) {i : Fin m} {E : ℝ} {s0 s : Tri n} (h : DR A x i E s0 s) (k : ℕ) :
    DR A x i E s0 ((domRound A x i)^[k] s) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact DR_round hA hx ih

noncomputable def Bad (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (s : Tri n) : Finset (Fin n) :=
  s.1.filter (fun j => (∑ k ∈ s.1, A i k ^ 2) / K < A i j ^ 2)

lemma stable (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (s : Tri n) (k : ℕ) :
    Bad A i ((domRound A x i)^[k] s) = ∅ ∨ ((domRound A x i)^[k] s).1.card + k ≤ s.1.card := by
  induction k with
  | zero => right; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set t := (domRound A x i)^[k] s with ht
    by_cases hb : Bad A i t = ∅
    · have : domRound A x i t = t := by
        unfold domRound
        rw [dif_neg]
        rw [Finset.not_nonempty_iff_eq_empty]; exact hb
      rw [this]; exact Or.inl hb
    · right
      have hne : (Bad A i t).Nonempty := Finset.nonempty_iff_ne_empty.2 hb
      have hc : t.1.card + k ≤ s.1.card := ih.resolve_left hb
      unfold domRound
      unfold Bad at hne
      rw [dif_pos hne]
      dsimp only
      have hjm := Finset.min'_mem _ hne
      have := Finset.card_erase_add_one (Finset.mem_filter.1 hjm).1
      omega

lemma domRemove_bad (A : Matrix (Fin m) (Fin n) ℝ) (x : Fin n → ℝ) (i : Fin m) (s : Tri n) :
    Bad A i (domRemove A x i s) = ∅ := by
  unfold domRemove
  rcases stable A x i s n with h | h
  · exact h
  · have h1 : s.1.card ≤ n := by
      simpa using Finset.card_le_univ s.1
    have : ((domRound A x i)^[n] s).1 = ∅ := Finset.card_eq_zero.1 (by omega)
    unfold Bad; rw [this]; simp

/-! ### Cleanup -/

/-- What `cleanup` does, given `Pre` (and the scale invariant when not initializing). -/
structure CleanSpec (A : Matrix (Fin m) (Fin n) ℝ) (init : Bool) (st st' : St m n) : Prop where
  pre : Pre A st'
  x_eq : st'.x = st.x
  V_eq : st'.V = Finset.univ.filter (fun j => |st.x j| < 1)
  V_sub : st'.V ⊆ st.V
  T_sub : ∀ i, st'.T i ⊆ st.T i
  d_eq : ∀ i, d A st' i = d A st i
  q_le : ∀ i, q A st' i ≤ q A st i
  spread : ∀ i, ∀ j ∈ st'.T i, A i j ^ 2 ≤ q A st' i / K
  scale : ∀ i, IsMedium A st' i → 0 < st'.r i ∧ q A st' i ≤ st'.r i ^ 2 ∧
    st'.r i ^ 2 < 4 * q A st' i ∧ st'.r i ≤ K
  r_le : init = false → ∀ i, IsMedium A st i → IsMedium A st' i → st'.r i ≤ st.r i

lemma scaleCand_spec (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (T : Finset (Fin n))
    (hq : 0 < ∑ j ∈ T, A i j ^ 2) :
    0 < scaleCand A i T ∧ ∑ j ∈ T, A i j ^ 2 ≤ scaleCand A i T ^ 2 ∧
      scaleCand A i T ^ 2 < 4 * ∑ j ∈ T, A i j ^ 2 := by
  obtain ⟨j0, hj0, hj0'⟩ : ∃ j ∈ T, 0 < A i j ^ 2 := by
    by_contra h
    push Not at h
    have := Finset.sum_nonpos h
    linarith
  have hT : T.Nonempty := ⟨j0, hj0⟩
  unfold scaleCand
  simp only [dif_pos hT]
  set a := T.sup' hT (fun j => |A i j|) with ha
  have ha0 : 0 < a := by
    have h1 : |A i j0| ≤ a := Finset.le_sup' (fun j => |A i j|) hj0
    have h2 : 0 < |A i j0| := abs_pos.2 (fun h => by rw [h] at hj0'; simp at hj0')
    linarith
  have haq : a ^ 2 ≤ ∑ j ∈ T, A i j ^ 2 := by
    obtain ⟨j1, hj1, e⟩ := Finset.exists_mem_eq_sup' hT (fun j => |A i j|)
    rw [ha, e, sq_abs]
    exact Finset.single_le_sum (f := fun k => A i k ^ 2) (fun _ _ => sq_nonneg _) hj1
  have hex : ∃ k : ℕ, (∑ j ∈ T, A i j ^ 2) ≤ (a * 2 ^ k) ^ 2 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ j ∈ T, A i j ^ 2) / a ^ 2) (one_lt_two (α := ℝ))
    refine ⟨k, ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [div_lt_iff₀ (by positivity)] at hk
    have h2 : (2 : ℝ) ^ k ≤ (2 ^ k) ^ 2 := by nlinarith
    rw [mul_pow]
    nlinarith [sq_nonneg a]
  rw [dif_pos hex]
  refine ⟨by positivity, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
  · rw [h0]; simp; linarith
  · have hmin := Nat.find_min hex (Nat.sub_lt h0 one_pos)
    have e : Nat.find hex = (Nat.find hex - 1) + 1 := by omega
    rw [e, pow_succ (2 : ℝ)]
    push Not at hmin
    have e2 : (a * (2 ^ (Nat.find hex - 1) * 2)) ^ 2 = 4 * (a * 2 ^ (Nat.find hex - 1)) ^ 2 := by
      ring
    rw [e2]; linarith

lemma cleanup_spec {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    (init : Bool) {st : St m n} (hP : Pre A st) (hS : init = false → Sc A st) :
    CleanSpec A init st (cleanup A init st) := by
  set Fz := st.V.filter (fun j => ¬ |st.x j| < 1) with hFz
  set s0 : Fin m → Tri n := fun i =>
    (st.T i \ Fz, st.c i + ∑ j ∈ st.T i ∩ Fz, A i j * st.x j, st.Dom i) with hs0
  set R : Fin m → Tri n := fun i => domRemove A st.x i (s0 i) with hR
  set st' := cleanup A init st with hst'
  have hxx : st'.x = st.x := rfl
  have hV : st'.V = st.V \ Fz := rfl
  have hTT : ∀ i, st'.T i = (R i).1 := fun _ => rfl
  have hcc : ∀ i, st'.c i = (R i).2.1 := fun _ => rfl
  have hrr : ∀ i, st'.r i = newScale A init st (R i).1 i := fun _ => rfl
  have hDD : ∀ i, st'.Dom i = (R i).2.2 := fun _ => rfl
  have hsplit : ∀ i (f : Fin n → ℝ), ∑ j ∈ st.T i \ Fz, f j + ∑ j ∈ st.T i ∩ Fz, f j
      = ∑ j ∈ st.T i, f j := fun i f => by
    rw [add_comm]; exact Finset.sum_inter_add_sum_sdiff _ _ _
  have hDR : ∀ i, DR A st.x i ((∑ j, A i j * st.x j) - d A st i) (s0 i) (R i) := by
    intro i
    refine DR_iter hA hP.hx (s := s0 i) ?_ n
    refine ⟨subset_rfl, subset_rfl, rfl, ?_, rfl, hP.herr i, ?_⟩
    · exact Finset.disjoint_of_subset_left Finset.sdiff_subset (hP.hdisj i)
    · rcases hP.hacc i with h | h
      · exact Or.inl h
      · right
        have : Real.sqrt (∑ j ∈ st.T i \ Fz, A i j ^ 2) ≤ Real.sqrt (q A st i) :=
          Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun _ _ _ => sq_nonneg _))
        change ∑ j ∈ st.Dom i, |A i j| + 8 * Real.sqrt (∑ j ∈ st.T i \ Fz, A i j ^ 2) ≤ 32
        linarith
  have hTsub : ∀ i, st'.T i ⊆ st.T i \ Fz := fun i => (hDR i).sub
  have hd : ∀ i, d A st' i = d A st i := by
    intro i
    have h1 := (hDR i).keep
    unfold d
    rw [hcc, hTT, hxx, h1]
    simp only [hs0]
    have := hsplit i (fun j => A i j * st.x j)
    linarith
  have hVeq : st'.V = Finset.univ.filter (fun j => |st.x j| < 1) := by
    ext j
    rw [hV]
    simp only [hFz, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_and,
      not_not]
    constructor
    · rintro ⟨h1, h2⟩; exact h2 h1
    · intro h
      refine ⟨?_, fun _ => h⟩
      by_contra hc
      rw [hP.hout j hc] at h
      exact lt_irrefl _ h
  have hq : ∀ i, q A st' i ≤ q A st i := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg ((hTsub i).trans Finset.sdiff_subset)
      (fun _ _ _ => sq_nonneg _)
  have hpre : Pre A st' := by
    constructor
    · exact hP.hx
    · intro j hj
      rw [hVeq] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
      exact le_antisymm (hP.hx j) hj
    · intro i j hj
      have := hTsub i hj
      rw [Finset.mem_sdiff] at this
      rw [hV, Finset.mem_sdiff]
      exact ⟨hP.hT i this.1, this.2⟩
    · exact fun i => (hDR i).disj
    · intro i j hj
      rcases hP.hcov i j hj with h | h | h
      · by_cases hf : j ∈ Fz
        · right; right; rw [hV, Finset.mem_sdiff]; exact fun hh => hh.2 hf
        · have : j ∈ (R i).1 ∪ (R i).2.2 := by
            rw [(hDR i).union, Finset.mem_union]
            exact Or.inl (Finset.mem_sdiff.2 ⟨h, hf⟩)
          rcases Finset.mem_union.1 this with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inl ((hDR i).dom h))
      · right; right; rw [hV, Finset.mem_sdiff]; exact fun hh => h hh.1
    · intro i
      rw [hd i, hxx, hDD]
      exact (hDR i).err
    · intro i
      exact (hDR i).acc
  have hsc : ∀ i, IsMedium A st' i → (0 < st'.r i ∧ q A st' i ≤ st'.r i ^ 2 ∧
      st'.r i ^ 2 < 4 * q A st' i ∧ st'.r i ≤ K) ∧
      (init = false → IsMedium A st i → st'.r i ≤ st.r i) := by
    intro i hm
    have hm' : 0 < ∑ j ∈ (R i).1, A i j ^ 2 ∧ ∑ j ∈ (R i).1, A i j ^ 2 ≤ K ^ 2 := hm
    have hqq : q A st' i = ∑ j ∈ (R i).1, A i j ^ 2 := rfl
    obtain ⟨c0, c1, c2⟩ := scaleCand_spec A i _ hm'.1
    have hK : ∑ j ∈ (R i).1, A i j ^ 2 ≤ K ^ 2 := hm'.2
    have hK0 : (0:ℝ) < K := by rw [K_eq]; norm_num
    rw [hrr, hqq]
    unfold newScale
    rw [if_pos hm']
    split_ifs with hc
    · refine ⟨⟨lt_min hK0 c0, ?_, ?_, min_le_left _ _⟩, ?_⟩
      · rcases min_cases K (scaleCand A i (R i).1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> assumption
      · exact lt_of_le_of_lt (pow_le_pow_left₀ (lt_min hK0 c0).le (min_le_right _ _) 2) c2
      · intro hi hmed
        rcases hc with hc | hc
        · rw [hi] at hc; exact absurd hc Bool.false_ne_true
        · exact absurd hmed.2 (not_le.2 hc)
    · push Not at hc
      obtain ⟨hi, hnl⟩ := hc
      have hi' : init = false := by simpa using hi
      have hmed : IsMedium A st i :=
        ⟨lt_of_lt_of_le hm'.1 (hq i), not_lt.1 hnl⟩
      obtain ⟨r0, r1, r2⟩ := hS hi' i hmed
      have hqle : ∑ j ∈ (R i).1, A i j ^ 2 ≤ st.r i ^ 2 := le_trans (hq i) r1
      refine ⟨⟨lt_min r0 c0, ?_, ?_, le_trans (min_le_left _ _) r2⟩, fun _ _ => min_le_left _ _⟩
      · rcases min_cases (st.r i) (scaleCand A i (R i).1) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
          assumption
      · exact lt_of_le_of_lt (pow_le_pow_left₀ (lt_min r0 c0).le (min_le_right _ _) 2) c2
  refine ⟨hpre, hxx, hVeq, ?_, fun i => (hTsub i).trans Finset.sdiff_subset, hd, hq, ?_,
    fun i hm => (hsc i hm).1, fun hi i hmed hm => (hsc i hm).2 hi hmed⟩
  · rw [hV]; exact Finset.sdiff_subset
  · intro i j hj
    have hb := domRemove_bad A st.x i (s0 i)
    by_contra hc
    have : j ∈ Bad A i (R i) := Finset.mem_filter.2 ⟨hj, not_le.1 hc⟩
    rw [hb] at this
    simp at this

/-! ### The update -/

lemma tau_nonneg (n : ℕ) : 0 ≤ tau n := by
  unfold tau eta K Hc; positivity

lemma tstar_nonneg {st : St m n} (hx : ∀ j, |st.x j| ≤ 1) (h : Fin n → ℝ) : 0 ≤ tstar st h := by
  unfold tstar
  split_ifs with hne
  · refine Finset.le_inf' _ _ (fun j _ => div_nonneg ?_ (abs_nonneg _))
    linarith [hx j]
  · exact tau_nonneg n

lemma tstep_nonneg {st : St m n} (hx : ∀ j, |st.x j| ≤ 1) (h : Fin n → ℝ) : 0 ≤ tstep st h :=
  le_min (tau_nonneg n) (tstar_nonneg hx h)

lemma xi_eq (st : St m n) (h : Fin n → ℝ) : xi st h = 1 ∨ xi st h = -1 := by
  unfold xi
  split_ifs
  · exact Or.inl rfl
  · dsimp only
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inl rfl

lemma abs_xi (st : St m n) (h : Fin n → ℝ) : |xi st h| = 1 := by
  rcases xi_eq st h with e | e <;> rw [e] <;> simp

/-- The segment of the update stays in the cube. -/
lemma segment_cube {st : St m n} (hx : ∀ j, |st.x j| ≤ 1) (h : Fin n → ℝ)
    (hsupp : ∀ j, j ∉ st.V → h j = 0) (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (j : Fin n) :
    |st.x j + θ * (xi st h * tstep st h) * h j| ≤ 1 := by
  by_cases hj : h j = 0
  · simp [hj, hx j]
  have hjV : j ∈ st.V := by
    by_contra hc; exact hj (hsupp j hc)
  have ht0 := tstep_nonneg hx h
  have hts : tstep st h ≤ tstar st h := min_le_right _ _
  have hne : (st.V.filter (fun j => h j ≠ 0)).Nonempty := ⟨j, Finset.mem_filter.2 ⟨hjV, hj⟩⟩
  have h2 : tstar st h ≤ (1 - |st.x j|) / |h j| := by
    unfold tstar
    rw [dif_pos hne]
    exact Finset.inf'_le _ (Finset.mem_filter.2 ⟨hjV, hj⟩)
  have h3 : tstep st h * |h j| ≤ 1 - |st.x j| :=
    (le_div_iff₀ (abs_pos.2 hj)).1 (hts.trans h2)
  have h4 : |θ * (xi st h * tstep st h) * h j| ≤ tstep st h * |h j| := by
    rw [abs_mul, abs_mul, abs_mul, abs_xi, abs_of_nonneg h0, abs_of_nonneg ht0, one_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left ht0 h1) (abs_nonneg _)
  have h5 := abs_add_le (st.x j) (θ * (xi st h * tstep st h) * h j)
  linarith

lemma preState_pre {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} (hP : Pre A st)
    (h : Fin n → ℝ) (hsupp : ∀ j, j ∉ st.V → h j = 0) : Pre A (preState st h) := by
  have hxv : ∀ j, (preState st h).x j
      = if j ∈ st.V then st.x j + xi st h * tstep st h * h j else st.x j := fun _ => rfl
  constructor
  · intro j
    rw [hxv]
    split_ifs
    · simpa using segment_cube hP.hx h hsupp 1 zero_le_one le_rfl j
    · exact hP.hx j
  · intro j hj
    have hj' : j ∉ st.V := hj
    rw [hxv, if_neg hj']
    exact hP.hout j hj'
  · exact hP.hT
  · exact hP.hdisj
  · exact hP.hcov
  · intro i
    set Δ := fun j => (preState st h).x j - st.x j with hΔ
    have hΔ0 : ∀ j, j ∉ st.V → Δ j = 0 := fun j hj => by
      simp only [hΔ, hxv, if_neg hj, sub_self]
    have hx' : ∀ j, (preState st h).x j = st.x j + Δ j := fun j => by simp only [hΔ]; ring
    have hkey : ∑ j, A i j * Δ j
        = ∑ j ∈ st.T i, A i j * Δ j + ∑ j ∈ st.Dom i, A i j * Δ j := by
      rw [← Finset.sum_union (hP.hdisj i)]
      refine (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => ?_)).symm
      rw [Finset.mem_union, not_or] at hj
      by_cases ha : A i j = 0
      · simp [ha]
      rcases hP.hcov i j ha with c | c | c
      · exact absurd c hj.1
      · exact absurd c hj.2
      · rw [hΔ0 j c, mul_zero]
    have e : (∑ j, A i j * (preState st h).x j) - d A (preState st h) i
        - ∑ j ∈ (preState st h).Dom i, A i j * (preState st h).x j
        = (∑ j, A i j * st.x j) - d A st i - ∑ j ∈ st.Dom i, A i j * st.x j := by
      have hD : (preState st h).Dom i = st.Dom i := rfl
      have hTT : (preState st h).T i = st.T i := rfl
      have hc : (preState st h).c i = st.c i := rfl
      unfold d
      simp only [hD, hTT, hc, hx', mul_add, Finset.sum_add_distrib]
      rw [hkey]; ring
    rw [e]
    exact hP.herr i
  · exact hP.hacc

/-! ### The states of a run -/

structure Clean (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Prop where
  pre : Pre A st
  V_eq : st.V = Finset.univ.filter (fun j => |st.x j| < 1)
  spread : ∀ i, ∀ j ∈ st.T i, A i j ^ 2 ≤ q A st i / K
  scale : ∀ i, IsMedium A st i → 0 < st.r i ∧ q A st i ≤ st.r i ^ 2 ∧
    st.r i ^ 2 < 4 * q A st i ∧ st.r i ≤ K

lemma Clean.sc {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} (h : Clean A st) : Sc A st :=
  fun i hm => ⟨(h.scale i hm).1, (h.scale i hm).2.1, (h.scale i hm).2.2.2⟩

lemma CleanSpec.clean {A : Matrix (Fin m) (Fin n) ℝ} {init : Bool} {st st' : St m n}
    (h : CleanSpec A init st st') : Clean A st' :=
  ⟨h.pre, by rw [h.x_eq]; exact h.V_eq, h.spread, h.scale⟩

lemma initState_pre (A : Matrix (Fin m) (Fin n) ℝ) : Pre A (initState A) := by
  have hd : ∀ i, d A (initState A) i = 0 := fun i => by simp [d, initState]
  constructor
  · simp [initState]
  · intro j hj; exact absurd (Finset.mem_univ j) hj
  · intro i; exact Finset.subset_univ _
  · intro i; simp [initState]
  · intro i j hj; exact Or.inl (by simp [initState, hj])
  · intro i; rw [hd]; simp [initState]
  · intro i; exact Or.inl rfl

lemma d_initState (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : d A (initState A) i = 0 := by
  simp [d, initState]

lemma init_spec {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1) :
    CleanSpec A true (initState A) (cleanup A true (initState A)) :=
  cleanup_spec hA true (initState_pre A) (fun h => absurd h (by simp))

lemma step_spec {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    {st : St m n} (hC : Clean A st) (h : Fin n → ℝ) (hsupp : ∀ j, j ∉ st.V → h j = 0) :
    Pre A (preState st h) ∧ Sc A (preState st h) ∧
      CleanSpec A false (preState st h) (step A st h) := by
  have h1 := preState_pre hC.pre h hsupp
  have h2 : Sc A (preState st h) := hC.sc
  exact ⟨h1, h2, cleanup_spec hA false h1 (fun _ => h2)⟩

lemma run_clean {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    {N : ℕ} {sts : ℕ → St m n} {hs : ℕ → Fin n → ℝ} (hr : IsPrefixRun A N sts hs) :
    ∀ k ≤ N, Clean A (sts k) := by
  intro k
  induction k with
  | zero => intro _; rw [hr.1]; exact (init_spec hA).clean
  | succ k ih =>
    intro hk
    have hC := ih (by omega)
    obtain ⟨_, hg, he⟩ := hr.2 k (by omega)
    rw [he]
    exact (step_spec hA hC (hs k) hg.1).2.2.clean

lemma run_step {A : Matrix (Fin m) (Fin n) ℝ} (hA : ∀ j, ∑ i, A i j ^ 2 ≤ 1)
    {N : ℕ} {sts : ℕ → St m n} {hs : ℕ → Fin n → ℝ} (hr : IsPrefixRun A N sts hs)
    (k : ℕ) (hk : k < N) :
    Pre A (preState (sts k) (hs k)) ∧ Sc A (preState (sts k) (hs k)) ∧
      CleanSpec A false (preState (sts k) (hs k)) (sts (k + 1)) := by
  have hC := run_clean hA hr k hk.le
  obtain ⟨_, hg, he⟩ := hr.2 k hk
  rw [he]
  exact step_spec hA hC (hs k) hg.1

end VecBalPoly.Dev.Inv

namespace VecBalPoly

open Matrix

end VecBalPoly
end

section
set_option autoImplicit false

namespace VecBalPoly.Dev.L32

open VecBalPoly Matrix VecBalPoly.Dev.Inv
open Classical

variable {m n : ℕ}

noncomputable def rowC (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m)
    (v : Fin n → ℝ) : ℝ :=
  (if IsMedium A st i then ∑ σ : Bool, w A st i σ * (∑ j, p A st i j * v j) ^ 2 else 0)
    + (if IsLarge A st i then 1 / K * ∑ j, p A st i j * v j ^ 2 else 0)

noncomputable def Qf (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v : Fin n → ℝ) : ℝ :=
  ∑ i, rowC A st i v + eta n * (∑ j ∈ st.V, v j) ^ 2

lemma form_vecMulVec (a v : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.vecMulVec a a *ᵥ v) = (∑ j, a j * v j) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => by ring))

lemma form_diagonal (a v : Fin n → ℝ) :
    v ⬝ᵥ (Matrix.diagonal a *ᵥ v) = ∑ j, a j * v j ^ 2 := by
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mulVec_diagonal]; ring

lemma form_sum {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    v ⬝ᵥ ((∑ i ∈ s, F i) *ᵥ v) = ∑ i ∈ s, v ⬝ᵥ (F i *ᵥ v) := by
  rw [Matrix.sum_mulVec, dotProduct_sum]

lemma form_M (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v : Fin n → ℝ) :
    v ⬝ᵥ (M A st *ᵥ v) = Qf A st v := by
  unfold M W B Qf rowC
  rw [add_mulVec, add_mulVec, dotProduct_add, dotProduct_add, Finset.sum_add_distrib,
    ← Finset.sum_filter, ← Finset.sum_filter]
  congr 1
  · congr 1
    · rw [form_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [form_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [smul_mulVec, dotProduct_smul, form_vecMulVec, smul_eq_mul]
    · rw [smul_mulVec, dotProduct_smul, form_sum, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [form_diagonal]
  · rw [smul_mulVec, dotProduct_smul, form_vecMulVec, smul_eq_mul]
    congr 2
    simp only [oneV, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

lemma p_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (j : Fin n) :
    0 ≤ p A st i j := sq_nonneg _

lemma w_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (σ : Bool) :
    0 ≤ w A st i σ := by
  unfold w
  have : 0 ≤ st.r i ^ 4 := by positivity
  positivity

lemma eta_nonneg (n : ℕ) : 0 ≤ eta n := by
  unfold eta K; positivity

lemma p_sum (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (f : Fin n → ℝ) :
    ∑ j, p A st i j * f j = ∑ j ∈ st.T i, A i j ^ 2 * f j := by
  unfold p b
  simp only [ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_mul,
    zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

lemma p_mono (A : Matrix (Fin m) (Fin n) ℝ) {st st' : St m n} (i : Fin m)
    (h : st'.T i ⊆ st.T i) (j : Fin n) : p A st' i j ≤ p A st i j := by
  unfold p b
  by_cases h1 : j ∈ st'.T i
  · rw [if_pos h1, if_pos (h h1)]
  · rw [if_neg h1]; split_ifs <;> simp [sq_nonneg]

lemma rowC_nonneg (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (i : Fin m) (v : Fin n → ℝ) :
    0 ≤ rowC A st i v := by
  unfold rowC
  refine add_nonneg ?_ ?_
  · split_ifs
    · exact Finset.sum_nonneg (fun σ _ => mul_nonneg (w_nonneg _ _ _ _) (sq_nonneg _))
    · exact le_rfl
  · split_ifs
    · refine mul_nonneg (by rw [K_eq]; norm_num) ?_
      exact Finset.sum_nonneg (fun j _ => mul_nonneg (p_nonneg _ _ _ _) (sq_nonneg _))
    · exact le_rfl

lemma Qf_abs (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v : Fin n → ℝ) :
    Qf A st v ≤ Qf A st (fun j => |v j|) := by
  have hsq : ∀ (s : Finset (Fin n)) (c : Fin n → ℝ), (∀ j, 0 ≤ c j) →
      (∑ j ∈ s, c j * v j) ^ 2 ≤ (∑ j ∈ s, c j * |v j|) ^ 2 := by
    intro s c hc
    refine sq_le_sq' ?_ ?_
    · rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le _) (hc j)
    · exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hc j))
  unfold Qf
  refine add_le_add (Finset.sum_le_sum (fun i _ => ?_)) (mul_le_mul_of_nonneg_left ?_
    (eta_nonneg n))
  · unfold rowC
    refine add_le_add ?_ ?_
    · split_ifs
      · exact Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left
          (hsq _ _ (p_nonneg A st i)) (w_nonneg _ _ _ _))
      · exact le_rfl
    · simp only [sq_abs]; exact le_rfl
  · simpa using hsq st.V (fun _ => 1) (fun _ => zero_le_one)

lemma Qf_mono (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (a a' : Fin n → ℝ)
    (h0 : ∀ j, 0 ≤ a j) (h : ∀ j, a j ≤ a' j) : Qf A st a ≤ Qf A st a' := by
  have hsq : ∀ (s : Finset (Fin n)) (c : Fin n → ℝ), (∀ j, 0 ≤ c j) →
      (∑ j ∈ s, c j * a j) ^ 2 ≤ (∑ j ∈ s, c j * a' j) ^ 2 := by
    intro s c hc
    refine pow_le_pow_left₀ (Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (h0 j))) ?_ 2
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (hc j))
  unfold Qf
  refine add_le_add (Finset.sum_le_sum (fun i _ => ?_)) (mul_le_mul_of_nonneg_left ?_
    (eta_nonneg n))
  · unfold rowC
    refine add_le_add ?_ ?_
    · split_ifs
      · exact Finset.sum_le_sum (fun σ _ => mul_le_mul_of_nonneg_left
          (hsq _ _ (p_nonneg A st i)) (w_nonneg _ _ _ _))
      · exact le_rfl
    · split_ifs
      · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) (by rw [K_eq]; norm_num)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (h0 j) (h j) 2) (p_nonneg _ _ _ _)
      · exact le_rfl
  · simpa using hsq st.V (fun _ => 1) (fun _ => zero_le_one)

/-! ### The top eigenvalue -/

def RS (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : Set ℝ :=
  {ρ : ℝ | ∃ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) ∧ ∑ j, v j ^ 2 = 1 ∧
    ρ = v ⬝ᵥ (M A st *ᵥ v)}

lemma L_eq (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) :
    L A st = if st.V = ∅ then 0 else sSup (RS A st) := rfl

lemma RS_bdd (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) : BddAbove (RS A st) := by
  refine ⟨Qf A st (fun _ => 1), ?_⟩
  rintro ρ ⟨v, _, h1, rfl⟩
  rw [form_M]
  refine (Qf_abs A st v).trans (Qf_mono A st _ _ (fun _ => abs_nonneg _) (fun j => ?_))
  refine (sq_le_one_iff_abs_le_one _).1 ?_
  rw [← h1]
  exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma RS_ne (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (h : st.V.Nonempty) :
    (RS A st).Nonempty := by
  obtain ⟨j, hj⟩ := h
  refine ⟨_, Pi.single j 1, fun k hk => ?_, ?_, rfl⟩
  · rw [Pi.single_eq_of_ne]; rintro rfl; exact hk hj
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [hk]
    · simp

lemma le_L (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (v : Fin n → ℝ)
    (h0 : ∀ j, j ∉ st.V → v j = 0) (h1 : ∑ j, v j ^ 2 = 1) : Qf A st v ≤ L A st := by
  have hne : st.V ≠ ∅ := by
    intro he
    have : ∀ j, v j = 0 := fun j => h0 j (by rw [he]; simp)
    simp [this] at h1
  rw [L_eq, if_neg hne]
  exact le_csSup (RS_bdd A st) ⟨v, h0, h1, (form_M A st v).symm⟩

lemma L_le (A : Matrix (Fin m) (Fin n) ℝ) (st : St m n) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ v : Fin n → ℝ, (∀ j, j ∉ st.V → v j = 0) → ∑ j, v j ^ 2 = 1 → Qf A st v ≤ c) :
    L A st ≤ c := by
  rw [L_eq]
  split_ifs with he
  · exact hc
  refine csSup_le (RS_ne A st (Finset.nonempty_iff_ne_empty.2 he)) ?_
  rintro ρ ⟨v, h0, h1, rfl⟩
  rw [form_M]
  exact h v h0 h1

/-! ### Scalar estimates -/

lemma newbar {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} {i : Fin m} (σ : Bool)
    (hd : d A st i = 0) (hr0 : 0 < st.r i) (hqr : q A st i ≤ st.r i ^ 2) (hrK : st.r i ≤ K)
    (hx : ∀ j, |st.x j| ≤ 1) :
    u A st i σ < -1 ∧ 2 * st.r i ^ 2 * w A st i σ ≤ 1 / K := by
  have hGq : G A st i ≤ q A st i := by
    refine Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (sq_nonneg _) ?_)
    nlinarith [sq_nonneg (st.x j)]
  set r := st.r i with hr
  rw [K_eq] at hrK
  have ht : 1 ≤ 16 / r := by rw [le_div_iff₀ hr0]; linarith
  set t := 16 / r with htdef
  have hG2 : G A st i / (2 * r ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hu : u A st i σ ≤ -512 * t + 1 / 2 + 192 := by
    unfold u
    rw [hd, ← hr, K_eq]
    have : (sgn σ * 0 - 2 * (16:ℝ) ^ 3) / r = -512 * t := by
      rw [htdef]; ring
    rw [this]; linarith
  refine ⟨by linarith, ?_⟩
  have e : 2 * r ^ 2 * w A st i σ = t ^ 2 * Real.exp (u A st i σ / 32) := by
    unfold w
    rw [← hr, K_eq, htdef]
    have : u A st i σ / (2 * 16) = u A st i σ / 32 := by norm_num
    rw [this]
    field_simp
  rw [e, K_eq]
  have h1 : t ≤ Real.exp (t - 1) := by
    have := Real.add_one_le_exp (t - 1); linarith
  have h2 : t ^ 2 ≤ Real.exp (2 * t - 2) := by
    have e2 : Real.exp (2 * t - 2) = Real.exp (t - 1) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [e2]; exact pow_le_pow_left₀ (by linarith) h1 2
  have h3 : Real.exp (u A st i σ / 32) ≤ Real.exp (-9 - (2 * t - 2)) :=
    Real.exp_le_exp.2 (by linarith)
  have h4 : t ^ 2 * Real.exp (u A st i σ / 32) ≤ Real.exp (-9) := by
    refine (mul_le_mul h2 h3 (Real.exp_pos _).le (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← Real.exp_add]; ring_nf
  have h5 : (2:ℝ) ^ 9 ≤ Real.exp 9 := by
    have e9 : Real.exp 9 = Real.exp 1 ^ 9 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e9]
    refine pow_le_pow_left₀ (by norm_num) ?_ 9
    have := Real.add_one_le_exp 1; linarith
  have h6 : Real.exp (-9) ≤ 1 / 16 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) h5)
  linarith

lemma keepbar {A : Matrix (Fin m) (Fin n) ℝ} {st st' : St m n} {i : Fin m} (σ : Bool)
    (hd : d A st' i = d A st i) (hr0 : 0 < st'.r i) (hrr : st'.r i ≤ st.r i)
    (hG0 : 0 ≤ G A st i) (hGG : G A st' i ≤ G A st i) (hG' : G A st' i ≤ st'.r i ^ 2)
    (hu : u A st i σ ≤ 0) :
    u A st' i σ ≤ u A st i σ ∧ w A st' i σ ≤ w A st i σ := by
  set r := st.r i with hr
  set r' := st'.r i with hr'
  have hr1 : 0 < r := lt_of_lt_of_le hr0 hrr
  set Q := sgn σ * d A st i - 2 * K ^ 3 with hQ
  have e1 : u A st i σ = Q * r⁻¹ + G A st i / 2 * r⁻¹ ^ 2 + 12 * K := by
    unfold u; rw [← hr, ← hQ]; ring
  have e2 : u A st' i σ = Q * r'⁻¹ + G A st' i / 2 * r'⁻¹ ^ 2 + 12 * K := by
    unfold u; rw [← hr', hd, ← hQ]; ring
  have hQr : Q ≤ -192 * r := by
    have h1 : Q * r⁻¹ ≤ -192 := by
      have : 0 ≤ G A st i / 2 * r⁻¹ ^ 2 := by positivity
      rw [K_eq] at e1; linarith
    have := mul_le_mul_of_nonneg_right h1 hr1.le
    rwa [mul_assoc, inv_mul_cancel₀ hr1.ne', mul_one] at this
  set X := r / r' with hX
  have hX1 : 1 ≤ X := by rw [hX, le_div_iff₀ hr0]; linarith
  have hs : r'⁻¹ - r⁻¹ = (X - 1) / r := by
    rw [hX]; field_simp
  have hs0 : 0 ≤ r'⁻¹ - r⁻¹ := by rw [hs]; exact div_nonneg (by linarith) hr1.le
  have hG'2 : G A st' i / 2 * (r'⁻¹ + r⁻¹) ≤ r := by
    have a1 : G A st' i * r'⁻¹ ≤ r := by
      rw [← div_eq_mul_inv, div_le_iff₀ hr0]
      nlinarith
    have a2 : G A st' i * r⁻¹ ≤ r := by
      rw [← div_eq_mul_inv, div_le_iff₀ hr1]
      nlinarith
    nlinarith
  have hdiff : u A st' i σ - u A st i σ ≤ -191 * (X - 1) := by
    have e3 : u A st' i σ - (Q * r⁻¹ + G A st' i / 2 * r⁻¹ ^ 2 + 12 * K)
        = (r'⁻¹ - r⁻¹) * (Q + G A st' i / 2 * (r'⁻¹ + r⁻¹)) := by rw [e2]; ring
    have h4 : Q * r⁻¹ + G A st' i / 2 * r⁻¹ ^ 2 + 12 * K ≤ u A st i σ := by
      rw [e1]
      have : G A st' i / 2 * r⁻¹ ^ 2 ≤ G A st i / 2 * r⁻¹ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have h5 : (r'⁻¹ - r⁻¹) * (Q + G A st' i / 2 * (r'⁻¹ + r⁻¹))
        ≤ (r'⁻¹ - r⁻¹) * (-191 * r) :=
      mul_le_mul_of_nonneg_left (by linarith) hs0
    have h6 : (r'⁻¹ - r⁻¹) * (-191 * r) = -191 * (X - 1) := by
      rw [hs]; field_simp
    linarith
  have hule : u A st' i σ ≤ u A st i σ := by linarith
  refine ⟨hule, ?_⟩
  have hXr : r = X * r' := by rw [hX]; field_simp
  have ew' : w A st' i σ = K ^ 2 / (2 * r ^ 4) * (X ^ 4 * Real.exp (u A st' i σ / (2 * K))) := by
    unfold w; rw [← hr']
    have : r ^ 4 = X ^ 4 * r' ^ 4 := by rw [← mul_pow, ← hXr]
    rw [this]
    have hX0 : X ≠ 0 := by positivity
    field_simp
  have ew : w A st i σ = K ^ 2 / (2 * r ^ 4) * Real.exp (u A st i σ / (2 * K)) := rfl
  rw [ew, ew']
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : X ≤ Real.exp (X - 1) := by
    have := Real.add_one_le_exp (X - 1); linarith
  have h2 : X ^ 4 ≤ Real.exp (4 * (X - 1)) := by
    have e4 : Real.exp (4 * (X - 1)) = Real.exp (X - 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [e4]; exact pow_le_pow_left₀ (by linarith) h1 4
  refine (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, K_eq]
  linarith

/-! ### Cleanup does not increase `L` -/

lemma L_mono {A : Matrix (Fin m) (Fin n) ℝ} {st st' : St m n}
    (hx : st'.x = st.x) (hxb : ∀ j, |st.x j| ≤ 1) (hV : st'.V ⊆ st.V)
    (hT : ∀ i, st'.T i ⊆ st.T i) (hd : ∀ i, d A st' i = d A st i)
    (hsc : Sc A st)
    (hsc' : ∀ i, IsMedium A st' i → 0 < st'.r i ∧ q A st' i ≤ st'.r i ^ 2 ∧ st'.r i ≤ K)
    (hr : ∀ i, IsMedium A st i → IsMedium A st' i → st'.r i ≤ st.r i)
    (hl : ∀ i, IsLarge A st i → d A st i = 0)
    (hu : ∀ i σ, IsMedium A st i → u A st i σ ≤ 0) :
    (∀ i σ, IsMedium A st i → IsMedium A st' i →
        u A st' i σ ≤ u A st i σ ∧ w A st' i σ ≤ w A st i σ) ∧
      (∀ i σ, IsLarge A st i → IsMedium A st' i → u A st' i σ < -1) ∧
      L A st' ≤ max (L A st) 0 := by
  have hxb' : ∀ j, |st'.x j| ≤ 1 := by rw [hx]; exact hxb
  have hq : ∀ i, q A st' i ≤ q A st i := fun i =>
    Finset.sum_le_sum_of_subset_of_nonneg (hT i) (fun _ _ _ => sq_nonneg _)
  have hG0 : ∀ (s : St m n), (∀ j, |s.x j| ≤ 1) → ∀ i j, 0 ≤ A i j ^ 2 * (1 - s.x j ^ 2) := by
    intro s hs i j
    have := (sq_le_one_iff_abs_le_one _).2 (hs j)
    exact mul_nonneg (sq_nonneg _) (by linarith)
  have hkeep : ∀ i σ, IsMedium A st i → IsMedium A st' i →
      u A st' i σ ≤ u A st i σ ∧ w A st' i σ ≤ w A st i σ := by
    intro i σ hm hm'
    obtain ⟨r0, rq, _⟩ := hsc' i hm'
    have hGq : G A st' i ≤ q A st' i := by
      refine Finset.sum_le_sum (fun j _ => mul_le_of_le_one_right (sq_nonneg _) ?_)
      nlinarith [sq_nonneg (st'.x j)]
    refine keepbar σ (hd i) r0 (hr i hm hm') ?_ ?_ (hGq.trans rq) (hu i σ hm)
    · exact Finset.sum_nonneg (fun j _ => hG0 st hxb i j)
    · unfold G
      rw [hx]
      exact Finset.sum_le_sum_of_subset_of_nonneg (hT i) (fun j _ _ => hG0 st hxb i j)
  have hnew : ∀ i σ, IsLarge A st i → IsMedium A st' i →
      u A st' i σ < -1 ∧ 2 * st'.r i ^ 2 * w A st' i σ ≤ 1 / K := by
    intro i σ hlg hm'
    obtain ⟨r0, rq, rK⟩ := hsc' i hm'
    exact newbar σ (by rw [hd]; exact hl i hlg) r0 rq rK hxb'
  refine ⟨hkeep, fun i σ a b => (hnew i σ a b).1, ?_⟩
  refine L_le A st' _ (le_max_right _ _) (fun v h0 h1 => ?_)
  refine (Qf_abs A st' v).trans (le_trans ?_ (le_max_left _ _))
  set a := fun j => |v j| with ha
  have a0 : ∀ j, 0 ≤ a j := fun j => abs_nonneg _
  have ha' : ∀ j, j ∉ st'.V → a j = 0 := fun j hj => by simp [ha, h0 j hj]
  have ha0 : ∀ j, j ∉ st.V → a j = 0 := fun j hj => ha' j (fun h => hj (hV h))
  have ha1 : ∑ j, a j ^ 2 = 1 := by simpa [ha, sq_abs] using h1
  refine le_trans ?_ (le_L A st a ha0 ha1)
  have hVsum : ∑ j ∈ st'.V, a j = ∑ j ∈ st.V, a j :=
    Finset.sum_subset hV (fun j _ hj => ha' j hj)
  unfold Qf
  rw [hVsum]
  refine add_le_add (Finset.sum_le_sum (fun i _ => ?_)) le_rfl
  have hpa : ∑ j, p A st' i j * a j ≤ ∑ j, p A st i j * a j :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (p_mono A i (hT i) j) (a0 j))
  have hpa0 : 0 ≤ ∑ j, p A st' i j * a j :=
    Finset.sum_nonneg (fun j _ => mul_nonneg (p_nonneg _ _ _ _) (a0 j))
  have hpa2 : ∑ j, p A st' i j * a j ^ 2 ≤ ∑ j, p A st i j * a j ^ 2 :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (p_mono A i (hT i) j) (sq_nonneg _))
  have hK0 : (0:ℝ) ≤ 1 / K := by rw [K_eq]; norm_num
  by_cases hm' : IsMedium A st' i
  · have hnl' : ¬ IsLarge A st' i := not_lt.2 hm'.2
    by_cases hm : IsMedium A st i
    · have hnl : ¬ IsLarge A st i := not_lt.2 hm.2
      unfold rowC
      rw [if_pos hm', if_neg hnl', if_pos hm, if_neg hnl]
      refine add_le_add (Finset.sum_le_sum (fun σ _ => ?_)) le_rfl
      exact mul_le_mul (hkeep i σ hm hm').2 (pow_le_pow_left₀ hpa0 hpa 2) (sq_nonneg _)
        (w_nonneg _ _ _ _)
    · have hlg : IsLarge A st i := by
        by_contra hc
        exact hm ⟨lt_of_lt_of_le hm'.1 (hq i), not_lt.1 hc⟩
      unfold rowC
      rw [if_pos hm', if_neg hnl', if_neg hm, if_pos hlg, add_zero, zero_add]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hpa2 hK0)
      obtain ⟨r0, rq, _⟩ := hsc' i hm'
      set S := ∑ j, p A st' i j * a j ^ 2 with hS
      have hS0 : 0 ≤ S :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (p_nonneg _ _ _ _) (sq_nonneg _))
      have hCS : (∑ j, p A st' i j * a j) ^ 2 ≤ q A st' i * S := by
        have hqs : q A st' i = ∑ j, p A st' i j := by
          have := p_sum A st' i (fun _ => 1)
          simp only [mul_one] at this
          exact this.symm
        rw [hqs, hS]
        refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => p_nonneg _ _ _ _)
          (fun j _ => mul_nonneg (p_nonneg _ _ _ _) (sq_nonneg _)) (fun j _ => le_of_eq (by ring))
      have hw : ∀ σ, w A st' i σ * (∑ j, p A st' i j * a j) ^ 2 ≤ 1 / K / 2 * S := by
        intro σ
        have h2 := (hnew i σ hlg hm').2
        have hw0 := w_nonneg A st' i σ
        have h3 : w A st' i σ * q A st' i ≤ 1 / K / 2 := by
          have := mul_le_mul_of_nonneg_left rq hw0
          nlinarith
        refine (mul_le_mul_of_nonneg_left hCS hw0).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h3 hS0
      rw [Fintype.sum_bool]
      have := hw true
      have := hw false
      linarith
  · by_cases hlg' : IsLarge A st' i
    · have hlg : IsLarge A st i := lt_of_lt_of_le hlg' (hq i)
      have hnm : ¬ IsMedium A st i := fun h => absurd h.2 (not_le.2 hlg)
      unfold rowC
      rw [if_neg hm', if_pos hlg', if_neg hnm, if_pos hlg]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hpa2 hK0)
    · have : rowC A st' i a = 0 := by
        unfold rowC; rw [if_neg hm', if_neg hlg', add_zero]
      rw [this]
      exact rowC_nonneg _ _ _ _

lemma Phi_mono {A : Matrix (Fin m) (Fin n) ℝ} {st st' : St m n}
    (hx : st'.x = st.x) (h : L A st' ≤ max (L A st) 0) : Phi A st' ≤ Phi A st := by
  unfold Phi
  rw [hx]
  have : max (L A st' - 1) 0 ≤ max (L A st - 1) 0 := by
    refine max_le ?_ (le_max_right _ _)
    rcases le_total (L A st) 0 with h0 | h0
    · rw [max_eq_right h0] at h
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left h0] at h
      exact le_trans (by linarith) (le_max_left _ _)
  exact sub_le_sub_right (pow_le_pow_left₀ (le_max_right _ _) this 3) _

end VecBalPoly.Dev.L32

namespace VecBalPoly

open VecBalPoly.Dev.Inv VecBalPoly.Dev.L32

theorem chk_lemma_3_2 :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (∀ j, ∑ i, A i j ^ 2 ≤ 1) → K < (n : ℝ) →
      L A (cleanup A true (initState A)) ≤ 2 / K ∧ Phi A (cleanup A true (initState A)) = 0 ∧
      (∀ i, d A (cleanup A true (initState A)) i = 0) ∧
      (∀ i σ, IsMedium A (cleanup A true (initState A)) i →
        u A (cleanup A true (initState A)) i σ < -1)) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (∀ j, ∑ i, A i j ^ 2 ≤ 1) → K < (n : ℝ) →
      ∀ (N : ℕ) (sts : ℕ → St m n) (hs : ℕ → Fin n → ℝ), IsPrefixRun A N sts hs →
      ∀ k < N,
        (∀ i, IsLarge A (preState (sts k) (hs k)) i → d A (preState (sts k) (hs k)) i = 0) →
        (∀ i σ, IsMedium A (preState (sts k) (hs k)) i →
          u A (preState (sts k) (hs k)) i σ ≤ 0) →
        (∀ i, d A (sts (k + 1)) i = d A (preState (sts k) (hs k)) i) ∧
        (∀ i σ, IsMedium A (preState (sts k) (hs k)) i → IsMedium A (sts (k + 1)) i →
          u A (sts (k + 1)) i σ ≤ u A (preState (sts k) (hs k)) i σ) ∧
        (∀ i σ, IsLarge A (preState (sts k) (hs k)) i → IsMedium A (sts (k + 1)) i →
          u A (sts (k + 1)) i σ < -1) ∧
        Phi A (sts (k + 1)) ≤ Phi A (preState (sts k) (hs k))) := by
  constructor
  · intro m n A hA hn
    have hS := init_spec (m := m) (n := n) hA
    set st := cleanup A true (initState A) with hst
    have hx0 : st.x = 0 := hS.x_eq
    have hd : ∀ i, d A st i = 0 := fun i => by rw [hS.d_eq, d_initState]
    have hK : (K:ℝ) = 16 := K_eq
    have hnew : ∀ i σ, IsMedium A st i →
        u A st i σ < -1 ∧ 2 * st.r i ^ 2 * w A st i σ ≤ 1 / K := by
      intro i σ hm
      obtain ⟨r0, rq, _, rK⟩ := hS.scale i hm
      exact newbar σ (hd i) r0 rq rK hS.pre.hx
    have hn0 : (0:ℝ) < n := by rw [hK] at hn; linarith
    have hL : L A st ≤ 2 / K := by
      refine L_le A st _ (by rw [hK]; norm_num) (fun v h0 h1 => ?_)
      have hrow : ∀ i, rowC A st i v ≤ 1 / K * ∑ j, A i j ^ 2 * v j ^ 2 := by
        intro i
        have hK0 : (0:ℝ) ≤ 1 / K := by rw [hK]; norm_num
        set S := ∑ j, p A st i j * v j ^ 2 with hSdef
        have hS0 : 0 ≤ S :=
          Finset.sum_nonneg (fun j _ => mul_nonneg (p_nonneg _ _ _ _) (sq_nonneg _))
        have hSA : S ≤ ∑ j, A i j ^ 2 * v j ^ 2 := by
          refine Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          unfold p b
          split_ifs
          · exact le_rfl
          · simp [sq_nonneg]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left hSA hK0)
        unfold rowC
        by_cases hm : IsMedium A st i
        · rw [if_pos hm, if_neg (show ¬ IsLarge A st i from not_lt.2 hm.2), add_zero]
          obtain ⟨r0, rq, _, _⟩ := hS.scale i hm
          have hCS : (∑ j, p A st i j * v j) ^ 2 ≤ q A st i * S := by
            have hqs : q A st i = ∑ j, p A st i j := by
              have := p_sum A st i (fun _ => 1)
              simp only [mul_one] at this
              exact this.symm
            rw [hqs, hSdef]
            refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => p_nonneg _ _ _ _)
              (fun j _ => mul_nonneg (p_nonneg _ _ _ _) (sq_nonneg _))
              (fun j _ => le_of_eq (by ring))
          have hw : ∀ σ, w A st i σ * (∑ j, p A st i j * v j) ^ 2 ≤ 1 / K / 2 * S := by
            intro σ
            have h2 := (hnew i σ hm).2
            have hw0 := w_nonneg A st i σ
            have h3 : w A st i σ * q A st i ≤ 1 / K / 2 := by
              have := mul_le_mul_of_nonneg_left rq hw0
              nlinarith
            refine (mul_le_mul_of_nonneg_left hCS hw0).trans ?_
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h3 hS0
          rw [Fintype.sum_bool]
          have := hw true
          have := hw false
          linarith
        · rw [if_neg hm, zero_add]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg hK0 hS0
      have hsum : ∑ i, rowC A st i v ≤ 1 / K := by
        refine (Finset.sum_le_sum (fun i _ => hrow i)).trans ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        refine mul_le_of_le_one_right (by rw [hK]; norm_num) ?_
        rw [← h1]
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (hA j)
      have hone : eta n * (∑ j ∈ st.V, v j) ^ 2 ≤ 1 / K := by
        have h2 : (∑ j ∈ st.V, v j) ^ 2 ≤ n := by
          refine (sq_sum_le_card_mul_sum_sq (s := st.V) (f := v)).trans ?_
          have a1 : ∑ j ∈ st.V, v j ^ 2 ≤ 1 := by
            rw [← h1]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => sq_nonneg _)
          have a2 : (st.V.card : ℝ) ≤ n := by
            exact_mod_cast (by simpa using Finset.card_le_univ st.V)
          have := mul_le_mul a2 a1 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg n)
          simpa using this
        refine (mul_le_mul_of_nonneg_left h2 (eta_nonneg n)).trans (le_of_eq ?_)
        unfold eta
        field_simp
      unfold Qf
      have e : (2:ℝ) / K = 1 / K + 1 / K := by ring
      rw [e]
      exact add_le_add hsum hone
    refine ⟨hL, ?_, hd, fun i σ hm => (hnew i σ hm).1⟩
    unfold Phi
    have : max (L A st - 1) 0 = 0 := by
      refine max_eq_right ?_
      rw [hK] at hL; linarith
    rw [this, hx0]
    simp
  · intro m n A hA _ N sts hs hr k hk hl hu
    obtain ⟨hP, hsc, hS⟩ := run_step hA hr k hk
    have h := L_mono (A := A) hS.x_eq hP.hx hS.V_sub hS.T_sub hS.d_eq hsc
      (fun i hm => ⟨(hS.scale i hm).1, (hS.scale i hm).2.1, (hS.scale i hm).2.2.2⟩)
      (fun i a b => hS.r_le rfl i a b) hl hu
    exact ⟨hS.d_eq, fun i σ a b => (h.1 i σ a b).1, h.2.1, Phi_mono hS.x_eq h.2.2⟩

end VecBalPoly
end

theorem solution : type_of% @VecBalPoly.chk_lemma_3_2 := @VecBalPoly.chk_lemma_3_2
