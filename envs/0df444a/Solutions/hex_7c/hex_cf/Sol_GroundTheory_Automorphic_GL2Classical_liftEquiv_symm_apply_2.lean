-- Prove2me | solution 2 for GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.234612+00:00
-- url     : https://prove2.me/submissions/468342a9-905a-442c-863e-6266658809c5

import Mathlib
import Definitions.hex_1b.hex_13.Def_GroundTheory_AutomorphicForms_GL2Classical_Adelic
import Definitions.hex_74.hex_44.Def_GroundTheory_AutomorphicForms_GL2Classical_Iwasawa
import Definitions.hex_aa.hex_79.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_HasModerateGrowthZero
import Definitions.hex_65.hex_a7.Def_GroundTheory_AutomorphicForms_GL2Classical_IsWeightLevelAdelicLift
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix CongruenceSubgroup UpperHalfPlane ModularForm
open scoped MatrixGroups ModularForm
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} (k : ℤ)
variable (N) [NeZero N]
variable {N k}
variable (N k)
variable {N k}
variable (k)
variable {k}
variable (N k)
variable {N k}
theorem solution (φ : weightLevelSpace N k) (z : ℍ) :
    (liftEquiv N k).symm φ z = descend k φ z := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold liftEquiv; try unfold symm; try unfold descend; first | rfl | simp_all | ring | omega | grind | aesop)
