-- Prove2me | solution 2 for GroundTheory.Automorphic.GL2Classical.reMat_map_ofReal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:45:03.623749+00:00
-- url     : https://prove2.me/submissions/a450201c-695b-4c2d-848b-c862b5165686

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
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
theorem solution (A : Matrix (Fin 2) (Fin 2) ℝ) : reMat (A.map (↑)) = A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
