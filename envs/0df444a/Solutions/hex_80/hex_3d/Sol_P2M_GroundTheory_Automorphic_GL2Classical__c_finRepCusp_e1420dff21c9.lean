-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical__c_finRepCusp_e1420dff21c9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:16:47.330655+00:00
-- url     : https://prove2.me/submissions/1e1efd61-3074-4f4b-ac3d-3b1cbfa22c79

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_ff.hex_f1.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModuleCusp___finRepCusp_580214b78766


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup ModularForm Complex
open UpperHalfPlane hiding I I_re I_im
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (x : archCompact ℚ 2) (g : FiniteAdelicGL ℚ 2) (ψ : cuspForms ℚ 2) :
    σc x (finRepCusp ℚ 2 g ψ) = finRepCusp ℚ 2 g (σc x ψ) :=
  gkModuleCusp_σ_finRepCusp x g ψ
end GroundTheory.Automorphic.GL2Classical
