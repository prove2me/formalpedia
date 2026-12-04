-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.archCompactRepCusp_cuspOp_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:28.365978+00:00
-- url     : https://prove2.me/submissions/fd5935c7-43db-402f-8223-a328335fdb93

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_24.hex_2b.Thm_GroundTheory_Automorphic_GL2Classical_archCompactRepCusp_cuspOp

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
open scoped MatrixGroups ModularForm Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
variable {N : ℕ} [NeZero N] {k : ℤ}
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (x : archCompact ℚ 2) (ψ : cuspForms ℚ 2) :
    archCompactRepCusp ℚ 2 x (cuspOp 1 ψ) = cuspOp 1 (archCompactRepCusp ℚ 2 x ψ) :=
  archCompactRepCusp_cuspOp x (by rw [Matrix.mul_one, Matrix.one_mul]) ψ
end GroundTheory.Automorphic.GL2Classical
