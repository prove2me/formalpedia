-- Prove2me | solution 1 for GlobalTheory.ThFr.canFn_entire
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:39:21.881261+00:00
-- url     : https://prove2.me/submissions/a0fa7b63-1d02-4934-99e5-2a4a85adbe83

import Mathlib
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_7c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CongruenceFiniteIndex
import Definitions.hex_11.hex_47.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChangeOfNormalisation
import Definitions.hex_2f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EntireEqZeroOrEqZeroOfMulEqZero
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MatRmulUnipMulHeadProj
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_a2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_LatDen
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Theorems.hex_f4.hex_75.Thm_GlobalTheory_ThFr_canFn_eq_canTh_mulVec
import Theorems.hex_a5.hex_ed.Thm_GlobalTheory_CanTh_differentiable_canTh
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (idx : Fin g ≃ X.Ψ × Fin r)
variable {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {x : Frame X.Ψ r}
variable (hs : IsSympl X bas) (hx : x ∈ X.dom)
include hs hx
namespace GlobalTheory.ThFr
theorem _root_.solution (a b : Fin g → ℝ) : Differentiable ℂ (canFn X bas idx a b x) := by
  have hf : canFn X bas idx a b x = fun z => canTh (tauMat X bas idx x) a b (hMat X bas idx x *ᵥ z) :=
    funext fun z => canFn_eq_canTh_mulVec idx a b z
  rw [hf]
  exact (GlobalTheory.CanTh.differentiable_canTh (tauMat_im_posDef idx hs hx) a b).comp
    (LinearMap.toContinuousLinearMap (hMat X bas idx x).mulVecLin).differentiable
end GlobalTheory.ThFr
