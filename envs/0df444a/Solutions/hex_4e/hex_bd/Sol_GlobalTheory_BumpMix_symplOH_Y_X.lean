-- Prove2me | solution 1 for GlobalTheory.BumpMix.symplOH_Y_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T21:59:09.017208+00:00
-- url     : https://prove2.me/submissions/7a723b1e-d720-4376-b757-f7abae1020ea

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_1f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaRestrictionDownWittTowerSurjective
import Definitions.hex_19.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionSumMulMiddleCoordinate
import Theorems.hex_04.hex_c1.Thm_GlobalTheory_FinTranslate_symplOH_skew
import Theorems.hex_b6.hex_f1.Thm_GlobalTheory_MixModel_HypDec_symplOH_extX_extY
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_MixModel_symplOH_skew
import Theorems.hex_0f.hex_25.Thm_GlobalTheory_SplitScalar_symplOH_skew
import Theorems.hex_65.hex_ca.Thm_GlobalTheory_WeilVacMove_symplOH_skew
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.BumpMix
variable {D : D7}
namespace GlobalTheory.BumpMix
theorem _root_.solution {S S₀ T : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (x a : Mx D T.rank ρ) :
    symplOH S T (d.extY T a) (d.extX T x) = -trHalf D (pairS T x a) := by
  rw [symplOH_skew, d.symplOH_extX_extY]
end GlobalTheory.BumpMix
