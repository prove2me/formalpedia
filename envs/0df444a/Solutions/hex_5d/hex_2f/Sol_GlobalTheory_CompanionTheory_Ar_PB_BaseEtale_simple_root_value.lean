-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.simple_root_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:46:04.022127+00:00
-- url     : https://prove2.me/submissions/9285fbc3-8d20-43f5-b5a8-dff24b5cab1e

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_e1.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_PolyVal_add
import Theorems.hex_29.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_PolyVal_mul
import Theorems.hex_70.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_polyVal_one
import Theorems.hex_b4.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_PolyVal_unique
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {x : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution (hz : z ∈ mcPts (mCoordIdeal x)) {μ A B : Polynomial Ω} {Qμ QA QB : Polynomial ℂ}
    (hμ : PolyVal x z μ Qμ) (hA : PolyVal x z A QA) (hB : PolyVal x z B QB)
    (hid : A * μ + B * Polynomial.derivative μ = 1) {t : Ω} {τ : ℂ} (ht : IsValueAt x t z τ)
    (hr : μ.eval t = 0) : Qμ.eval τ = 0 ∧ (Polynomial.derivative Qμ).eval τ ≠ 0 := by
  have h0 : Qμ.eval τ = 0 := by
    have := hμ.eval ht
    rw [hr] at this
    exact isValueAt_zero hz this
  refine ⟨h0, fun h1 => ?_⟩
  have h2 : PolyVal x z 1 (QA * Qμ + QB * Polynomial.derivative Qμ) := by
    rw [← hid]
    exact (hA.mul hμ).add (hB.mul hμ.derivative)
  have h3 := congrArg (Polynomial.eval τ) (h2.unique hz polyVal_one)
  simp [h0, h1] at h3
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
