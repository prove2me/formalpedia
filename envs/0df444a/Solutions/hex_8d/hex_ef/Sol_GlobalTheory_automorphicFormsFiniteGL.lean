-- Prove2me | solution 1 for GlobalTheory.automorphicFormsFiniteGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:58:54.84164+00:00
-- url     : https://prove2.me/submissions/8644c055-45a5-4f16-bdcf-bb1cb99b35d0

import Mathlib
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_99.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessAutomorphicGLOfEigenStatement
import Definitions.hex_80.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessTotallyComplexGLProofStatement
import Definitions.hex_83.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormsFiniteGL
import Theorems.hex_23.hex_ac.Thm_GlobalTheory_T_harishChandraFinitenessTotallyComplexGL_proof
import Theorems.hex_65.hex_8a.Thm_GlobalTheory_T_harishChandra_finiteness_automorphic_GL_of_eigen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL :=
  GlobalTheory.T.harishChandra_finiteness_automorphic_GL_of_eigen GlobalTheory.T.harishChandraFinitenessTotallyComplexGL_proof
end GlobalTheory
