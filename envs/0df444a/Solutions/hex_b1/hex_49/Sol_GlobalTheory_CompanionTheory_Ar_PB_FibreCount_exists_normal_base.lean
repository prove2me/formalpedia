-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FibreCount.exists_normal_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:08:59.343104+00:00
-- url     : https://prove2.me/submissions/52bb230a-b97e-44e2-ada4-2b14a415571b

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_ff.hex_77.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SameOrbitRefl
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_b5.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishingStatement
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
import Definitions.hex_1e.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFirstStatement
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticThirdStatement
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_55.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFifth
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibreCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.PB.FibreCount
theorem _root_.solution {σ : Type} (blk : σ → Option K) (c : ∀ k : NonPluckerBlocks blk, baseIdx ι blk k)
    (z : (Σ k, ι k) → ℂ) (hc : ∀ k, basePart blk z ⟨k, c k⟩ ≠ 0) :
    ∃ z₁, SameOrbit z₁ z ∧ ∀ k, basePart blk z₁ ⟨k, c k⟩ = 1 := by
  let t : K → ℂ := fun k => if hk : ∀ p, blk p ≠ some k then (z ⟨k, c ⟨k, hk⟩⟩)⁻¹ else 1
  have ht : ∀ k, t k ≠ 0 := fun k => by
    by_cases hk : ∀ p, blk p ≠ some k
    · simp only [t, dif_pos hk]
      exact inv_ne_zero (hc ⟨k, hk⟩)
    · simp only [t, dif_neg hk]
      exact one_ne_zero
  refine ⟨fun p => t p.1 * z p, ⟨t, ht, rfl⟩, fun k => ?_⟩
  obtain ⟨k, hk⟩ := k
  show t k * z ⟨k, c ⟨k, hk⟩⟩ = 1
  simp only [t, dif_pos hk]
  exact inv_mul_cancel₀ (hc ⟨k, hk⟩)
end GlobalTheory.CompanionTheory.Ar.PB.FibreCount
