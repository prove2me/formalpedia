-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical_gl2Complexify___ee27acbff811
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:39:26.639151+00:00
-- url     : https://prove2.me/submissions/bc5a79db-301f-49ca-8b7e-406cc26bbdcd

import Mathlib
import Definitions.hex_e5.hex_01.Def_GroundTheory_AutomorphicForms_GL2Classical_Smooth
import Definitions.hex_7f.hex_e5.Def_GroundTheory_AutomorphicForms_HarishChandraCentre
import Definitions.hex_70.hex_c3.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_SmoothKZ
import Definitions.hex_0f.hex_fe.Def_GroundTheory_AutomorphicForms_GL2Classical_Complexify
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra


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
theorem _root_.solution (X : (isExpLieAlgebra ℚ 2).lieSubalgebra) :
    gl2Complexify (UniversalEnvelopingAlgebra.ι ℝ X) =
      UniversalEnvelopingAlgebra.ι ℂ ((lieRealMat X).map (↑)) :=
  UniversalEnvelopingAlgebra.lift_ι_apply ℝ gl2ComplexifyLie X
end GroundTheory.Automorphic.GL2Classical
