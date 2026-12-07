-- Prove2me | solution 1 for GlobalTheory.Unf.FB.ThLaws.continuous_cenS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-07T21:21:07.814912+00:00
-- url     : https://prove2.me/submissions/5ced17e4-7b18-4303-ac80-c062d453da37

import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsIsFundU
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_4d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WittExtensionHomMulEmbeddedAnisotropic
import Definitions.hex_bb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnisotropicTermsMeanZeroUnipotentRadical
import Definitions.hex_d6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierBesselThetaCharIntegrandLaws
import Theorems.hex_46.hex_2b.Thm_GlobalTheory_FinTranslate_continuous_symplOH
import Theorems.hex_49.hex_ba.Thm_GlobalTheory_MixModel_continuous_mt
import Theorems.hex_32.hex_36.Thm_GlobalTheory_OrientedHeis_continuous_symplOH
import Theorems.hex_3f.hex_9f.Thm_GlobalTheory_RealWeil_continuous_mt
import Theorems.hex_d6.hex_3a.Thm_GlobalTheory_WeilVacMove_continuous_symplOH
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf GlobalTheory.Unf.FB
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.Unf.FB.ThLaws
variable {D : D7}
namespace GlobalTheory.Unf.FB.ThLaws
theorem _root_.solution {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (T : HSp D) (x : Mx D T.rank ρ) :
    Continuous (cenS d T x) := by
  unfold cenS
  exact GlobalTheory.OrientedHeis.continuous_symplOH continuous_const
    (continuous_const.matrix_mul (GlobalTheory.MixModel.continuous_mt S))
end GlobalTheory.Unf.FB.ThLaws
