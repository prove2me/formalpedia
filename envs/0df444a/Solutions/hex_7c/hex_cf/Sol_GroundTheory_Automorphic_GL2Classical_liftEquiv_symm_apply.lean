-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.liftEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:23:56.435318+00:00
-- url     : https://prove2.me/submissions/bca195eb-89ff-4e0e-9ab6-b8913ec462ad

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
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (φ : weightLevelSpace N k) (z : ℍ) :
    (liftEquiv N k).symm φ z = descend k φ z :=
  rfl
end GroundTheory.Automorphic.GL2Classical
