-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.complexOpGL2_map_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:53:45.069505+00:00
-- url     : https://prove2.me/submissions/42472e81-5913-4aee-b024-4dd1d656f701

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_33.hex_b4.Thm_GroundTheory_Automorphic_GL2Classical_realOpGL2_zero
import Theorems.hex_5a.hex_cd.Thm_GroundTheory_Automorphic_GL2Classical_reMat_map_ofReal
import Theorems.hex_8a.hex_58.Thm_GroundTheory_Automorphic_GL2Classical_imMat_map_ofReal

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
theorem _root_.solution (A : Matrix (Fin 2) (Fin 2) ℝ) :
    complexOpGL2 (A.map (↑)) = realOpGL2 A := by
  rw [complexOpGL2, reMat_map_ofReal, imMat_map_ofReal, realOpGL2_zero, smul_zero, add_zero]
end GroundTheory.Automorphic.GL2Classical
