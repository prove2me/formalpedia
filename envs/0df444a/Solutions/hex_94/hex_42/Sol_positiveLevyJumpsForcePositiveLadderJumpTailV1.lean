-- Prove2me | solution 1 for positiveLevyJumpsForcePositiveLadderJumpTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:00:01.506344+00:00
-- url     : https://prove2.me/submissions/62e44b96-3393-4054-b044-41f1727c468f

import Mathlib
open Set MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (Pi H W : Measure ℝ)
    (hPi : 0 < Pi (Ioi 0))
    (hW : ∀ y : ℝ, 0 < y → 0 < W (Icc 0 y))
    (hV : ∀ y : ℝ, 0 < y →
      H (Ioi y) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (y+z)) ∂W) :
    ∃ y : ℝ, 0 < y ∧ 0 < H (Ioi y) := by
  let A (n : ℕ) : Set ℝ := Ioi ((1:ℝ)/(n+1))
  have hUnion : (⋃ n, A n) = Ioi (0:ℝ) := by
    ext u
    constructor
    · intro hu
      obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
      exact (show 0 < (1:ℝ)/(n+1) by positivity).trans hn
    · intro hu
      have hp : 0 < u := hu
      obtain ⟨n,hn⟩ := exists_nat_gt (1/u)
      apply Set.mem_iUnion.mpr
      refine ⟨n,?_⟩
      change (1:ℝ)/((n:ℝ)+1) < u
      have hnp : 0 < (n:ℝ)+1 := by positivity
      apply (div_lt_iff₀ hnp).2
      have hf := (div_lt_iff₀ hp).1 hn
      nlinarith
  have hSome : ∃ n : ℕ, 0 < Pi (A n) := by
    by_contra! h
    have hA0 (n : ℕ) : Pi (A n) = 0 := le_antisymm (h n) zero_le
    have hZ := measure_iUnion_null_iff.mpr hA0
    exact (ne_of_gt hPi) (hUnion ▸ hZ)
  obtain ⟨n,hn⟩ := hSome
  let y : ℝ := (1:ℝ)/((n:ℝ)+1)/2
  have hy : 0 < y := by dsimp [y]; positivity
  let B : Set ℝ := Icc 0 y
  let a := Pi (A n)
  have hB : MeasurableSet B := measurableSet_Icc
  have hLower : 0 < a * W B := ENNReal.mul_pos hn.ne' (hW y hy).ne'
  refine ⟨y,hy,hLower.trans_le ?_⟩
  rw [hV y hy]
  calc
    a * W B = ∫⁻ z in B, a ∂W := by simp
    _ ≤ ∫⁻ z in B, Pi (Ioi (y+z)) ∂W := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hB] with z hz
      apply measure_mono
      intro u hu
      have hh : y+z ≤ (1:ℝ)/((n:ℝ)+1) := by
        have hz' : z ≤ y := hz.2
        dsimp only [y] at hz' ⊢
        linarith
      exact hh.trans_lt hu
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono
      (fun z hz => hz.1) le_rfl) le_rfl
