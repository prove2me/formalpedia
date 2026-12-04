-- Prove2me | solution 1 for nonnegativeClockGridIntegralBoundsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:56:49.140047+00:00
-- url     : https://prove2.me/submissions/9d49a6bc-c263-492f-ab1e-a8ea5bb15231

import Mathlib
open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (eta : Measure Real) (d r : Real) (hd : 0 < d) (hr : 0 ≤ r) (hr1 : r < 1)
    (hClock : ∀ n : Nat, eta (Ico (d*(n:Real)) (d*((n:Real)+1))) =
        ENNReal.ofReal ((1-r)*r^n))
    (B : Real → ENNReal) (hB : ∀ t : Real, B t ≤ 1)
    (hMon : ∀ s t : Real, 0 ≤ s → s ≤ t → B s ≤ B t) :
    (1-r) * (∑' n : Nat, r^n * (B (d*(n:Real))).toReal) ≤
      (∫⁻ t in Ici (0:Real), B t ∂eta).toReal ∧
    (∫⁻ t in Ici (0:Real), B t ∂eta).toReal ≤
      (1-r) * (∑' n : Nat, r^n * (B (d*((n:Real)+1))).toReal) := by
  let W (n : Nat) := (1-r)*r^n
  let A (n : Nat) := Ico (d*(n:Real)) (d*((n:Real)+1))
  have hA (n : Nat) : MeasurableSet (A n) := measurableSet_Ico
  have hW (n : Nat) : 0 ≤ W n := mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr _)
  have hWS : Summable W := (summable_geometric_of_lt_one hr hr1).mul_left _
  have hCover : (⋃ n, A n) = Ici (0 : Real) := by
    ext t
    simp only [mem_iUnion,mem_Ici]
    constructor
    · rintro ⟨n,hn⟩
      exact (mul_nonneg hd.le (Nat.cast_nonneg n)).trans hn.1
    · intro ht
      have hDiv : 0 ≤ t / d := div_nonneg ht hd.le
      refine ⟨⌊t/d⌋₊,?_,?_⟩
      · simpa [A,mul_comm] using (le_div_iff₀ hd).mp (Nat.floor_le hDiv)
      · simpa [A,mul_comm] using (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t/d))
  have hDisj : Pairwise (Disjoint on A) := by
    intro n m hnm
    wlog hlt : n < m generalizing n m
    · exact (this hnm.symm (by omega)).symm
    apply Set.disjoint_left.mpr
    intro t hn hm
    have hc : (n:Real) + 1 ≤ (m:Real) := by exact_mod_cast (show n+1 ≤ m by omega)
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hc hd.le).trans hm.1)) hn.2
  have hGrid (L : Nat → Real) :
      (∑' n : Nat, (eta (A n)) * B (L n)) =
        ENNReal.ofReal ((1-r) * (∑' n : Nat, r^n * (B (L n)).toReal)) := by
    let q (n : Nat) := W n * (B (L n)).toReal
    have hq (n : Nat) : 0 ≤ q n := mul_nonneg (hW n) ENNReal.toReal_nonneg
    have hbfin (n : Nat) : B (L n) ≠ ⊤ := ne_of_lt ((hB _).trans_lt ENNReal.one_lt_top)
    have hqW (n : Nat) : q n ≤ W n := mul_le_of_le_one_right (hW n)
       (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hB (L n)))
    have hqs : Summable q := Summable.of_nonneg_of_le hq hqW hWS
    have hqeq : (∑' n : Nat, q n) = (1-r) * (∑' n : Nat, r^n * (B (L n)).toReal) := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro n
      dsimp [q,W]
      ring
    rw [← hqeq, ENNReal.ofReal_tsum_of_nonneg hq hqs]
    apply tsum_congr
    intro n
    rw [show eta (A n) = ENNReal.ofReal (W n) from hClock n]
    dsimp [q]
    rw [ENNReal.ofReal_mul (hW n),ENNReal.ofReal_toReal (hbfin n)]
  rw [← hCover,lintegral_iUnion hA hDisj]
  have hlo (n : Nat) :
      eta (A n) * B (d*(n:Real)) ≤ ∫⁻ t in A n, B t ∂eta := by
    rw [mul_comm,← setLIntegral_const]
    apply setLIntegral_mono' (hA n)
    intro t ht
    exact hMon _ _ (mul_nonneg hd.le (Nat.cast_nonneg n)) ht.1
  have hhi (n : Nat) :
      (∫⁻ t in A n, B t ∂eta) ≤ eta (A n) * B (d*((n:Real)+1)) := by
    rw [mul_comm,← setLIntegral_const]
    apply setLIntegral_mono' (hA n)
    intro t ht
    exact hMon _ _ ((mul_nonneg hd.le (Nat.cast_nonneg n)).trans ht.1) ht.2.le
  have hl := ENNReal.tsum_le_tsum hlo
  have hh := ENNReal.tsum_le_tsum hhi
  rw [hGrid] at hl hh
  have hfin : (∑' n : Nat, ∫⁻ t in A n, B t ∂eta) ≠ ⊤ := ne_of_lt (hh.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨?_,?_⟩
  · have hz := ENNReal.toReal_mono hfin hl
    rwa [ENNReal.toReal_ofReal (by positivity)] at hz
  · have hz := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
    rwa [ENNReal.toReal_ofReal (by positivity)] at hz

