-- Prove2me | solution 1 for GroundTheory.Global.range_ideleClassNorm_hilbertClassField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:52:39.497227+00:00
-- url     : https://prove2.me/submissions/8c66f3f0-d614-476d-bbce-d25ae32817bb

import Mathlib
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_6e.hex_e6.Def_GroundTheory_GlobalFields_ClassFieldConsequences_HilbertClassField
import Theorems.hex_3a.hex_4f.Thm_GroundTheory_Global_Modulus_congruenceSubgroup_one
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup SemiLocal
open GroundTheory.LocalField (restrictAb le_maximalAbelianExtension)
open scoped nonZeroDivisors
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
namespace GroundTheory.Global
theorem _root_.solution :
    (ideleClassNorm K (hilbertClassField K Ω)).range =
      (standardOpenSubgroup K).map (IdeleClassGroup.mk K) := by
  rw [← Modulus.congruenceSubgroup_one]
  exact (Modulus.one : Modulus K).range_ideleClassNorm_rayClassField Ω
end GroundTheory.Global
