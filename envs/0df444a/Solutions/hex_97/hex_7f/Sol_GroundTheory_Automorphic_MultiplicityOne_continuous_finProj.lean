-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.continuous_finProj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:57:35.889074+00:00
-- url     : https://prove2.me/submissions/f1b33a7a-a2ac-472d-8f42-d5bbc8a7ad56

import Mathlib
import Definitions.hex_67.hex_1e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Smoothing
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Theorems.hex_8a.hex_4b.Thm_GroundTheory_Automorphic_AutomorphicForm_continuous_finEmb
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul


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
theorem _root_.solution : Continuous (finProj K n) := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun u : AdelicGLn.FiniteAdelicGL K n =>
    finEmb K n u * (centralSection K n (detModule K n (finEmb K n u)))⁻¹
  exact continuous_finEmb.mul ((continuous_centralSection.comp
    (continuous_detModule.comp continuous_finEmb)).inv)
end GroundTheory.Automorphic.MultiplicityOne
