-- Prove2me | solution 1 for GroundTheory.Automorphic.MultiplicityOne.archProj_mem_levelSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:19:34.046872+00:00
-- url     : https://prove2.me/submissions/9d6789d8-4dbc-4ef7-a752-526a12ad128c

import Mathlib
import Definitions.hex_0c.hex_28.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevel
import Definitions.hex_36.hex_75.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteLevelGroups
import Definitions.hex_ab.hex_ae.Def_GroundTheory_AutomorphicForms_MultiplicityOne_OpenSubgroupRep
import Definitions.hex_c7.hex_3f.Def_GroundTheory_AutomorphicForms_MultiplicityOne_FiniteFactor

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
set_option linter.unusedSectionVars false
open Reduction AutomorphicForm RightCosetSpace CuspidalSpectrum
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.MultiplicityOne
theorem _root_.solution (U : Subgroup (AdelicGLn.FiniteAdelicGL K n)) (A : ArchUnits K n) :
    archProj K n A ∈ levelSubgroup K n U := by
  rw [mem_levelSubgroup, finComp_archProj]
  exact U.one_mem
end GroundTheory.Automorphic.MultiplicityOne
