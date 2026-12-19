-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.Mod.esGen_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T13:24:37.768633+00:00
-- url     : https://prove2.me/submissions/a424092f-7d00-4cf6-b8b2-4917ae9b9ca9

import Definitions.hex_d9.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_IdealSplitHolds
import Definitions.hex_39.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_OrdGen
import Definitions.hex_c0.hex_71.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsHeckeCorrespondenceOnIntegralShimuraModel
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsPIsogenyKernelEqSubgroupScheme
import Definitions.hex_4b.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MEsNorm
import Definitions.hex_5b.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_QuotObjLink
import Theorems.hex_37.hex_bb.Thm_UpperTheory_Cb_exists_heckeCorrespondence_on_integral_shimuraModel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.crystallineComparison UpperTheory.Gal.crystallineComparison.Mod
namespace UpperTheory.Gal.crystallineComparison.Mod
theorem _root_.solution : EsGen := UpperTheory.Cb.exists_heckeCorrespondence_on_integral_shimuraModel
end UpperTheory.Gal.crystallineComparison.Mod
