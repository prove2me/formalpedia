-- Prove2me | solution 1 for UpperTheory.V.TR.continuous_infId
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:58:08.791022+00:00
-- url     : https://prove2.me/submissions/a8d1657c-e8ff-4f26-8654-ab55abf080a1

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_ac.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatVecUOfIsSphericalU
import Definitions.hex_c1.hex_8d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RealCusp
import Theorems.hex_f7.hex_e7.Thm_UpperTheory_V_TR_continuous_infEq
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TR
variable (E : Type) [Field E] [NumberField E]
variable [IsTotallyReal E]
namespace UpperTheory.V.TR
theorem _root_.solution : Continuous (infId E) :=
  Continuous.units_map _ (continuous_const.add ((continuous_infEq E).prodMk continuous_const :
    Continuous fun x : Rinf E => ((infEq E x, 0) : InfiniteAdeleRing E × Af E)))
end UpperTheory.V.TR
