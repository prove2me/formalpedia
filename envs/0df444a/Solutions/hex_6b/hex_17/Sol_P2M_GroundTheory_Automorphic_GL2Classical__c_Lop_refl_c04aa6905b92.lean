-- Prove2me | solution 1 for P2M_GroundTheory_Automorphic_GL2Classical__c_Lop_refl_c04aa6905b92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:15.381782+00:00
-- url     : https://prove2.me/submissions/ede4e234-d7fd-444e-9bdd-bba9eb1e2841

import Mathlib
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Definitions.hex_b4.hex_34.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslatesIrreducible
import Definitions.hex_8b.hex_3d.Def_GroundTheory_AutomorphicForms_GL2Classical_IrreducibleSpan
import Theorems.hex_24.hex_2b.Thm_GroundTheory_Automorphic_GL2Classical_archCompactRepCusp_cuspOp
import Theorems.hex_aa.hex_9e.Thm_GroundTheory_Automorphic_GL2Classical_cuspOp_smul
import Theorems.hex_da.hex_54.Thm_GroundTheory_Automorphic_GL2Classical_kMatC_of_minus
import Theorems.hex_92.hex_e4.Thm_GroundTheory_Automorphic_GL2Classical_minus_lowerMat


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
theorem _root_.solution {x : archCompact ℚ 2} {w : ℂ} {hw : w ≠ 0} (hK : kMat x = toReal epsilon * kGL w hw)
    (ψ : cuspForms ℚ 2) : σc x (Lop ψ) = (-(w / starRingEnd ℂ w)) • Rop (σc x ψ) := by
  rw [archCompactRepCusp_cuspOp x (B' := (-(w / starRingEnd ℂ w)) • raiseMat)
    (by rw [kMatC_of_minus hK]; exact minus_lowerMat w hw), cuspOp_smul, LinearMap.smul_apply]
end GroundTheory.Automorphic.GL2Classical
