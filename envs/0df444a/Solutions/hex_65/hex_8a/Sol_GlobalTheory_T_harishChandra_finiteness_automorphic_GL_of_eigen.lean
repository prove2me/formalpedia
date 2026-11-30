-- Prove2me | solution 1 for GlobalTheory.T.harishChandra_finiteness_automorphic_GL_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:24.261362+00:00
-- url     : https://prove2.me/submissions/66278eac-22a3-47ac-86fb-d0db85782848

import Mathlib
import Definitions.hex_19.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessAutomorphicGLOfEigen
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_99.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraFinitenessAutomorphicGLOfEigenStatement
import Theorems.hex_66.hex_cb.Thm_GlobalTheory_HCF_automorphicFormsFiniteGL_of_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.HCF.CoreFiniteGL → GlobalTheory.Published.AutomorphicFormsFiniteGL := by
  first | exact @GlobalTheory.HCF.automorphicFormsFiniteGL_of_core | exact GlobalTheory.HCF.automorphicFormsFiniteGL_of_core | (intros; apply GlobalTheory.HCF.automorphicFormsFiniteGL_of_core <;> assumption)
end _root_.GlobalTheory.T
