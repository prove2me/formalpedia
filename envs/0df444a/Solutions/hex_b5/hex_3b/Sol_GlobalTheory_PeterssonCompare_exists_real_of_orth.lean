-- Prove2me | solution 1 for GlobalTheory.PeterssonCompare.exists_real_of_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:30:20.426944+00:00
-- url     : https://prove2.me/submissions/ece6dbb6-aa69-4460-ab25-3e1e67496018

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_77.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OrthoStatementPf
import Definitions.hex_8a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LintegralUnfoldArithmeticQuotientDoubleCosetsStatement
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigidStatement
import Definitions.hex_0b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDiscreteArithGroupImageRealUnitaryStatement
import Definitions.hex_87.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMeasurePreservingFrameChangeProportionalHeStatement
import Definitions.hex_56.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetNeZeroOfOrth
import Theorems.hex_87.hex_6d.Thm_GlobalTheory_PeterssonCompare_det_ne_zero_of_orth
import Theorems.hex_02.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_inv
import Theorems.hex_8d.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_mul
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_49.hex_96.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_rmul
import Theorems.hex_9b.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_gram_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PeterssonCompare
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf (lact_mul lact_one lact_rmul lact_inv)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.PeterssonCompare
theorem _root_.solution (X : Data E r) {y z : Frame X.Ψ r} (hy : y ∈ OrthFr X) (hz : z ∈ OrthFr X) :
    ∃ s : RealGrp X, ∀ τ, mat z τ = mat y τ * ((s τ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
  have key : ∀ τ : X.Ψ, ∃ u : Upq r X.p0, mat z τ = mat y τ * ((u : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) := by
    intro τ
    have hb := det_ne_zero_of_orth X hy τ
    have hd : ((mat y τ)⁻¹ * mat z τ).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (inv_ne_zero hb) (det_ne_zero_of_orth X hz τ)
    have e : mat z τ = mat y τ * ((mat y τ)⁻¹ * mat z τ) := (Matrix.mul_nonsing_inv_cancel_left _ _ hb.isUnit).symm
    refine ⟨⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hd, ?_⟩, e⟩
    have h1 := hz τ
    rw [e, FrameDegreeData.gram_mul, hy τ] at h1
    exact h1
  choose s hs using key
  exact ⟨s, hs⟩
end GlobalTheory.PeterssonCompare
