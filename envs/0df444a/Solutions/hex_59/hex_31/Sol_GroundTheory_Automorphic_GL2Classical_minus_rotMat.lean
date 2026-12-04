-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.minus_rotMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:17:17.592388+00:00
-- url     : https://prove2.me/submissions/ad8eaf15-fca1-4edd-8b09-0bb422e2893f

import Mathlib
import Definitions.hex_e5.hex_61.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenformTranslates
import Definitions.hex_07.hex_72.Def_GroundTheory_AutomorphicForms_GL2Classical_WeightOperators
import Definitions.hex_a3.hex_ac.Def_GroundTheory_AutomorphicForms_GL2Classical_ZFinite
import Definitions.hex_0d.hex_68.Def_GroundTheory_AutomorphicForms_GL2Classical_KFinite
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_93.hex_af.Def_GroundTheory_AutomorphicForms_GL2Classical_CuspWeights
import Theorems.hex_b8.hex_21.Thm_GroundTheory_Automorphic_GL2Classical_kgc_rotMat
import Theorems.hex_2b.hex_fb.Thm_GroundTheory_Automorphic_GL2Classical_epsC_rotMat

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
theorem _root_.solution (w : ℂ) (hw : w ≠ 0) :
    epsC * kgc w hw * rotMat = ((-1 : ℂ) • rotMat) * (epsC * kgc w hw) := by
  rw [Matrix.mul_assoc, kgc_rotMat, ← Matrix.mul_assoc, epsC_rotMat, neg_one_smul, Matrix.neg_mul,
    Matrix.neg_mul, Matrix.mul_assoc]
end GroundTheory.Automorphic.GL2Classical
