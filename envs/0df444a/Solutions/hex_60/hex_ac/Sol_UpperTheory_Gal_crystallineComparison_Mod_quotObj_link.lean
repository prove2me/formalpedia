-- Prove2me | solution 1 for UpperTheory.Gal.crystallineComparison.Mod.quotObj_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T14:11:06.428434+00:00
-- url     : https://prove2.me/submissions/6840eba7-c22c-4995-9537-a67a609583d7

import Definitions.hex_d9.hex_b9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_IdealSplitHolds
import Definitions.hex_39.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_OrdGen
import Definitions.hex_c0.hex_71.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsHeckeCorrespondenceOnIntegralShimuraModel
import Definitions.hex_a5.hex_e5.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsPIsogenyKernelEqSubgroupScheme
import Definitions.hex_4b.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_MEsNorm
import Definitions.hex_5b.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AnnihilatorModels_QuotObjLink
import Theorems.hex_ee.hex_b3.Thm_UpperTheory_Cb_exists_pIsogeny_kernel_eq_subgroupScheme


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
theorem _root_.solution : QuotObj := UpperTheory.Cb.exists_pIsogeny_kernel_eq_subgroupScheme
end UpperTheory.Gal.crystallineComparison.Mod
