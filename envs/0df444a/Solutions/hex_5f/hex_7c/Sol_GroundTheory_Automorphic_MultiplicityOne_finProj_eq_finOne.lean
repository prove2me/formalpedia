-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.finProj_eq_finOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:31:37.580895+00:00
-- url     : https://prove2.me/submissions/b65c437e-5819-4f51-9848-937ce501f4cb

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Theorems.hex_ff.hex_22.Thm_GroundTheory_Automorphic_MultiplicityOne_finProj_of_mem
import Theorems.hex_fc.hex_e5.Thm_GroundTheory_Automorphic_AutomorphicForm_finEmb_mem_maxCompact
import Theorems.hex_71.hex_28.Thm_GroundTheory_Automorphic_Reduction_maxCompact_le_normOneGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.MultiplicityOne
open Reduction AutomorphicForm CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution (u : AdelicGLn.integralFiniteGL K n) :
    finProj K n u = finOne K n u :=
  finProj_of_mem (maxCompact_le_normOneGL (finEmb_mem_maxCompact u.2))
end GroundTheory.Automorphic.MultiplicityOne
