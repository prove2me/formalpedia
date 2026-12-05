-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceCriticalEsscherSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:18.547515+00:00
-- url     : https://prove2.me/submissions/2390c3db-9d1d-4806-9e44-a0ccbc8efa05

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_29.hex_7b.Thm_Kyprianou_Ch08_StageB_source_result81_filtered_avram_model
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Theorems.hex_d0.hex_cf.Thm_Kyprianou_Ch08_StageB_rightSecantAndInverseQuotientLimit

open Filter Set MeasureTheory ProbabilityTheory AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

private theorem criticalLimit (ψ : ℝ → ℝ)
    (hConv : ConvexOn ℝ (Ici (0 : ℝ)) ψ)
    (hRoot : ∀ q : ℝ, 0 ≤ q → IsScaleTransformDomainBridge ψ q)
    (p : ℝ) (hp : 0 ≤ p) :
    let c := Phi ψ p
    HasFiniteRightSlopeAt ψ c ∧ HasEsscherCoefficientLimit ψ c ∧
      esscherDownCoefficient ψ c p = selectedRightSlope ψ c := by
  intro c
  have hCp : 0 ≤ c ∧ ψ c = p := (hRoot p hp).1.2.1
  obtain ⟨L,hS,hI⟩ := rightSecantAndInverseQuotientLimit ψ (Phi ψ) hConv
    (fun q hq => (hRoot q hq).1.2.1) (fun q hq => (hRoot q hq).2) p hp
  have hL : HasFiniteRightSlopeAt ψ c := ⟨L,hS⟩
  have hQ : HasEsscherCoefficientLimit ψ c := ⟨L,by
    simpa only [hCp.2] using hI⟩
  refine ⟨hL,hQ,?_⟩
  rw [esscherDownCoefficient,if_pos hCp.2.symm]
  exact (tendsto_nhds_unique (Classical.epsilon_spec hQ)
    (by simpa only [hCp.2] using hI)).trans
    (tendsto_nhds_unique hS (Classical.epsilon_spec hL))

/-- At the Chapter 8 critical tilt, the finite right slope exists and
    is exactly the selected critical Esscher coefficient. -/
theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p : ℝ) (hp : 0 ≤ p) :
    let c := Phi ψ p
    HasFiniteRightSlopeAt ψ c ∧ HasEsscherCoefficientLimit ψ c ∧
      esscherDownCoefficient ψ c p = selectedRightSlope ψ c := by
  obtain ⟨F,A,_,hExp⟩ := source_result81_filtered_avram_model Ω P D ψ hψ
  have hConv : ConvexOn ℝ (Ici (0 : ℝ)) ψ :=
    (levy_laplace_exponent_convexOn_nonnegative A).congr fun b hb => hExp b hb
  exact criticalLimit ψ hConv (sourceUpperPassageTransformV1 Ω P D ψ hψ).1 p hp
