-- Prove2me | solution 1 for CompanionTheory.Lime.BM.shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T16:50:08.343157+00:00
-- url     : https://prove2.me/submissions/54dfcc6e-8a22-43e1-91df-3ea2b97447bc

import Definitions.hex_82.hex_a7.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_DDForm
import Definitions.hex_11.hex_5a.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AtFormAdm
import Definitions.hex_48.hex_3c.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_BesselOrbitConvolutions_BesselNonvanishingL2
import Definitions.hex_4f.hex_59.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AtFormAdmOne
import Theorems.hex_e3.hex_71.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_beBessel
import Theorems.hex_c8.hex_75.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_beConv
import Theorems.hex_3c.hex_a9.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_normIdSm
import Theorems.hex_4f.hex_9c.Thm_CompanionTheory_D_Upq_BesselFunctionalConstruction_shape_of
import Theorems.hex_48.hex_2b.Thm_CompanionTheory_Lime_BM_shape_of
import Theorems.hex_93.hex_d5.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_shape_of
import Theorems.hex_2c.hex_0a.Thm_Formalism_MainNotions_DiscreteSeriesInnerProducts_schurH
import Theorems.hex_70.hex_3c.Thm_PI_WBL_NIS_schurH
import Theorems.hex_f2.hex_d9.Thm_PI_WBL_S5_psiConst


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM
open Formalism.FourierDecayAlt.P CompanionTheory.D.Upq
namespace CompanionTheory.Lime.BM
theorem _root_.solution (hU : UniqGap) : Shape := by
  exact shape_of hU PI.WBL.S5.psiConst PI.WBL.NIS.schurH BesselFunctionalConstruction.beConv BesselFunctionalConstruction.normIdSm BesselFunctionalConstruction.beBessel
end CompanionTheory.Lime.BM
