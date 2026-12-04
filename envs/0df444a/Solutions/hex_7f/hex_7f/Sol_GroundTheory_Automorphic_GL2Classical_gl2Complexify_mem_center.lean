-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.gl2Complexify_mem_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:51:56.047482+00:00
-- url     : https://prove2.me/submissions/5f5bbb81-eb45-49dc-a2d0-596ab6a3729e

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_6d.hex_1d.Thm_P2M_GroundTheory_Automorphic_GL2Classical___eq_gl2Complexify_add_2877150a7c48
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_24.hex_9c.Thm_GroundTheory_Automorphic_HarishChandra_mem_center_of_commute_e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution {z : UEnv ℚ 2} (hz : z ∈ (isExpLieAlgebra ℚ 2).centerU) :
    gl2Complexify z ∈ Subalgebra.center ℂ (HarishChandra.U 2) := by
  have hc : ∀ X : (isExpLieAlgebra ℚ 2).lieSubalgebra,
      gl2Complexify (UniversalEnvelopingAlgebra.ι ℝ X) * gl2Complexify z =
        gl2Complexify z * gl2Complexify (UniversalEnvelopingAlgebra.ι ℝ X) := by
    intro X
    rw [← map_mul, ← map_mul, (Subalgebra.mem_center_iff.1 hz) (UniversalEnvelopingAlgebra.ι ℝ X)]
  refine HarishChandra.mem_center_of_commute_e fun a => ?_
  rw [HarishChandra.e, ι_eq_gl2Complexify_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hc, hc]
end GroundTheory.Automorphic.GL2Classical
