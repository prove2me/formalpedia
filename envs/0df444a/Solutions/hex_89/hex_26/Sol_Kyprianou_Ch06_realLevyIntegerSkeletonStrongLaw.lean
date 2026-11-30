-- Prove2me | solution 1 for Kyprianou.Ch06.realLevyIntegerSkeletonStrongLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:54:05.258774+00:00
-- url     : https://prove2.me/submissions/bf4af3ae-36d4-4842-b9f6-12245adbc90d

import Theorems.hex_5c.hex_7c.Thm_Kyprianou_Ch06_Bridges_realLevySourceToPublished
import Theorems.hex_5b.hex_58.Thm_Kyprianou_Ch04_ito43_levy_nat_grid_independent
import Theorems.hex_38.hex_87.Thm_Kyprianou_Ch01_iidRealMarkStrongLawBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The integer skeleton of a finite-mean real Levy process satisfies the strong law. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (hInt : Integrable (X 1) P) :
    ∀ᵐ w ∂P, Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * X (n:NNReal) w)
      atTop (nhds (∫ w, X 1 w ∂P)) := by
  let Z : NNReal → Omega → ℝ := fun t w => if t = 0 then 0 else X t w
  let D : ℕ → Omega → ℝ := fun n w => Z ((n+1:ℕ):NNReal) w - Z (n:NNReal) w
  have hZ := Bridges.realLevySourceToPublished P X hX
  have hi : iIndepFun D P := Kyprianou.Ch04.ito43_levy_nat_grid_independent P Z hZ
    (fun n : ℕ => (n:NNReal)) (fun a b h => by change (a:NNReal) ≤ (b:NNReal); exact_mod_cast h)
  have hAE : ∀ᵐ w ∂P, ∀ t, Z t w = X t w := by
    filter_upwards [hX.2.1] with w hw
    intro t
    by_cases ht : t=0
    · simp [Z,ht,hw]
    · simp [Z,ht]
  have hD (n : ℕ) : IdentDistrib (D n) (X 1) P P := by
    have hm : Measurable (D n) := by
      have hZm (t : NNReal) : Measurable (Z t) := by
        by_cases ht : t = 0
        · simp [Z,ht]
        · simpa [Z,ht] using hX.1 t
      exact (hZm _).sub (hZm _)
    refine ⟨hm.aemeasurable,(hX.1 1).aemeasurable,?_⟩
    have he : D n =ᵐ[P] fun w => X ((n:NNReal)+1) w-X (n:NNReal) w := by
      filter_upwards [hAE] with w hw
      simp [D,hw,Nat.cast_add]
    rw [Measure.map_congr he]
    exact hX.2.2.1 (n:NNReal) 1
  have h0 := (hD 0).integrable_iff.mpr hInt
  have hident (n : ℕ) : IdentDistrib (D n) (D 0) P P := (hD n).trans (hD 0).symm
  have hs := Kyprianou.Ch01.iidRealMarkStrongLawBridge P D h0 hi hident
  rw [(hD 0).integral_eq] at hs
  filter_upwards [hs,hAE] with w hw hz
  apply hw.congr
  intro n
  have hsum : ∑ i ∈ Finset.range n, D i w = Z (n:NNReal) w := by
    have ht (m : ℕ) : ∑ i ∈ Finset.range m, D i w = Z (m:NNReal) w := by
      induction m with
      | zero => simp [Z]
      | succ m ih =>
        rw [Finset.sum_range_succ,ih]
        change Z (m:NNReal) w + (Z ((m+1:ℕ):NNReal) w - Z (m:NNReal) w) = _
        ring
    exact ht n
  rw [hsum,hz]
