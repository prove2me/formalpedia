-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_real_tilt_density_martingale
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:30:37.93989+00:00
-- url     : https://prove2.me/submissions/4105343d-a78c-49b1-911a-49c05e016fd7

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_f5.hex_17.Def_Kyprianou_Ch03_EsscherDensity
import Theorems.hex_a3.hex_a9.Thm_Kyprianou_Ch08_StageB_source_technicalEsscherDensityConsistency_v2
import Theorems.hex_cc.hex_d8.Thm_Kyprianou_Ch03_expMoment_forward
import Theorems.hex_7b.hex_a9.Thm_Kyprianou_Ch03_esscherDensityMartingaleRightContinuousV1
import Mathlib.Probability.Martingale.Basic

set_option autoImplicit false
open Set MeasureTheory Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (F : Filtration ℝ≥0 m) (hF : HasCompletedNaturalFiltration P D F)
    (ψ : ℝ → ℝ) (hψ : IsFullMomentLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (θ : ℝ) (hθ : Integrable (fun w => Real.exp (θ * D.X 1 w)) P) :
    let Z := fun (t : ℝ≥0) w => Real.exp (θ * D.X t w - ψ θ * (t : ℝ))
    Martingale Z F P ∧
      (∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t) ∧
      (∀ t : ℝ≥0, (∫ w, Z t w ∂P) = 1) := by
  intro Z
  have hd := source_technicalEsscherDensityConsistency_v2 Ω P D ψ θ hψ hθ
  have hin (t : ℝ≥0) : Integrable (fun w => Real.exp (θ * D.X t w)) P := by
    by_cases ht : 0 < t
    · exact (hd.2 t ht).1
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      simp [ht0,D.levy.start_zero,integrable_const]
  have hmass (t : ℝ≥0) : (∫ w, Z t w ∂P) = 1 := by
    by_cases ht : 0 < t
    · exact (hd.2 t ht).2.2.2
    · have ht0 : t = 0 := le_antisymm (le_of_not_gt ht) zero_le
      simp [Z,ht0,D.levy.start_zero]
  have hlarge := Kyprianou.Ch03.expMoment_forward P D.X D.levy D.triplet D.characteristic θ hin
  have h := Kyprianou.Ch03.esscherDensityMartingaleRightContinuousV1 P F D.X D.levy hF
    D.triplet D.characteristic θ hlarge
  have hlog := (hψ.2 θ 1 (by positivity) hθ).2
  change ψ θ = Real.log (∫ w, Real.exp (θ * D.X 1 w) ∂P) / ((1 : ℝ≥0) : ℝ) at hlog
  simp only [NNReal.coe_one, div_one] at hlog
  have hEq : Kyprianou.Ch03.esscherDensity D.X θ
      (Real.log (∫ w, Real.exp (θ * D.X 1 w) ∂P)) = Z := by
    rw [← hlog]
    rfl
  have hm : Martingale Z F P := hEq ▸ h.1
  have hr : ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => Z s w) (Ici t) t :=
    hEq ▸ h.2
  exact ⟨hm,hr,hmass⟩
