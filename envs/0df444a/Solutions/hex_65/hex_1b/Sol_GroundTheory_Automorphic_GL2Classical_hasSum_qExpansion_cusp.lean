-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.hasSum_qExpansion_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:46:50.325743+00:00
-- url     : https://prove2.me/submissions/ae2604e9-dc37-47f8-887f-13a360eeb4f4

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Theorems.hex_6e.hex_c7.Thm_GroundTheory_Automorphic_GL2Classical_one_mem_strictPeriods_Gamma0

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
open scoped MatrixGroups ModularForm Real
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GL2Classical
open AdelicGLn AutomorphicForm
set_option linter.unusedSectionVars false
variable {N : ℕ} [NeZero N] {k : ℤ}
variable (p : ℕ) [NeZero p]
local notation "𝕢₁" => Function.Periodic.qParam 1
variable [Fact p.Prime]
namespace GroundTheory.Automorphic.GL2Classical
theorem _root_.solution (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (τ : ℍ) :
    HasSum (fun n => (qExpansion 1 f).coeff n * 𝕢₁ (τ : ℂ) ^ n) (f τ) :=
  ModularForm.hasSum_qExpansion f one_pos one_mem_strictPeriods_Gamma0 τ
end GroundTheory.Automorphic.GL2Classical
