-- Prove2me | solution 1 for GroundTheory.Automorphic.HarishChandra.word_append
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T10:07:01.464999+00:00
-- url     : https://prove2.me/submissions/d945d853-f646-4b0d-889a-0e23374e4a23

import Mathlib
import Definitions.hex_ef.hex_c5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre_MemCenterOfCommuteE
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.HarishChandra
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ}
namespace GroundTheory.Automorphic.HarishChandra
theorem _root_.solution (v w : List (Fin n × Fin n)) : word (v ++ w) = word v * word w := by
  simp [word]
end GroundTheory.Automorphic.HarishChandra
