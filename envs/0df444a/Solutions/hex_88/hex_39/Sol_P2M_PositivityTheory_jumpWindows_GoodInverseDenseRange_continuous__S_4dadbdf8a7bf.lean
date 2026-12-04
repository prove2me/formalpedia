-- Prove2me | solution 1 for P2M_PositivityTheory_jumpWindows_GoodInverseDenseRange_continuous__S_4dadbdf8a7bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:50:29.877694+00:00
-- url     : https://prove2.me/submissions/fcf3187a-3a1b-4112-bccf-9b9bd8d0e74f

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox
import Definitions.hex_b4.hex_6f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_GoodInverseDenseRange
import Theorems.hex_c4.hex_45.Thm_PositivityTheory_jumpWindows_GoodInverseDenseRange_continuous_pInf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_c1.hex_bf.Thm_GlobalTheory_CuspRep_ContAut_continuous_pInf
import Theorems.hex_f2.hex_74.Thm_GlobalTheory_CuspRep_RankOne_continuous_pInf
import Theorems.hex_08.hex_6a.Thm_GlobalTheory_QNorm_NormOpen_continuous_eval
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.GoodInverseDenseRange
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.jumpWindows.GoodInverseDenseRange
theorem _root_.solution (S : Finset (Pl E)) : Continuous (ρS S) := by
  change Continuous fun y : Ad E => ((fun v : S => pLoc E v.1 (pFin E y)), pInf E y)
  refine Continuous.prodMk (continuous_pi fun v => ?_) continuous_pInf
  change Continuous fun y : InfiniteAdeleRing E × Af E => (y.2 : Af E) v.1
  exact (RestrictedProduct.continuous_eval v.1).comp continuous_snd
end PositivityTheory.jumpWindows.GoodInverseDenseRange
