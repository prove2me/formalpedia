-- Prove2me | solution 1 for VecBalPoly.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:34:47.898817+00:00
-- url     : https://prove2.me/submissions/2448a155-82b5-45f7-a870-7057bda866a5

import Mathlib
import Definitions.hex_7f.hex_13.Def_VecBalPoly_IsClean
import Definitions.hex_ff.hex_89.Def_VecBalPoly_IsPrefixRun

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

lemma Pre.dom_le {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} (h : Pre A st) (i : Fin m) :
    ∑ j ∈ st.Dom i, |A i j| ≤ 2 * K := by
  rw [K_eq]
  rcases h.hacc i with e | e
  · rw [e]; norm_num
  · have := Real.sqrt_nonneg (q A st i)
    linarith

lemma Pre.track {A : Matrix (Fin m) (Fin n) ℝ} {st : St m n} (h : Pre A st) (i : Fin m) :
    |(A *ᵥ st.x) i - d A st i| ≤ 4 * K := by
  have e : (A *ᵥ st.x) i = ∑ j, A i j * st.x j := rfl
  have h1 := h.herr i
  have h2 : |∑ j ∈ st.Dom i, A i j * st.x j| ≤ ∑ j ∈ st.Dom i, |A i j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (h.hx j)
  have h3 := h.dom_le i
  have h4 := abs_add_le ((∑ j, A i j * st.x j) - d A st i - ∑ j ∈ st.Dom i, A i j * st.x j)
    (∑ j ∈ st.Dom i, A i j * st.x j)
  rw [sub_add_cancel] at h4
  rw [e]; linarith

end VecBalPoly.Dev.Inv

namespace VecBalPoly

open Matrix

theorem chk_lemma_3_1 :
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ), (∀ j, ∑ i, A i j ^ 2 ≤ 1) → K < (n : ℝ) →
      ∀ (N : ℕ) (sts : ℕ → St m n) (hs : ℕ → Fin n → ℝ), IsPrefixRun A N sts hs →
        (∀ k ≤ N, ∀ i, ∑ j ∈ (sts k).Dom i, |A i j| ≤ 2 * K ∧
          |(A *ᵥ (sts k).x) i - d A (sts k) i| ≤ 4 * K) ∧
        (∀ k < N, ∀ i,
          |(A *ᵥ (preState (sts k) (hs k)).x) i - d A (preState (sts k) (hs k)) i| ≤ 4 * K) := by
  intro m n A hA _ N sts hs hr
  refine ⟨fun k hk i => ?_, fun k hk i => ?_⟩
  · have h := (Dev.Inv.run_clean hA hr k hk).pre
    exact ⟨h.dom_le i, h.track i⟩
  · exact (Dev.Inv.run_step hA hr k hk).1.track i

end VecBalPoly
end

theorem solution : type_of% @VecBalPoly.chk_lemma_3_1 := @VecBalPoly.chk_lemma_3_1
