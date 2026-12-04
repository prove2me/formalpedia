-- Prove2me | solution 1 for GroundTheory.Automorphic.GL2Classical.qExpansion_coeff_sub_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:04:32.034457+00:00
-- url     : https://prove2.me/submissions/1babf0dd-9054-4f09-b904-db39dae36445

import Mathlib
import Definitions.hex_89.hex_8e.Def_GroundTheory_AutomorphicForms_GL2Classical_TranslateSpanLeCuspForms
import Definitions.hex_b1.hex_27.Def_GroundTheory_AutomorphicForms_GL2Classical_EigenQExpansion
import Theorems.hex_9d.hex_2c.Thm_GroundTheory_Automorphic_GL2Classical_qExpansion_coeff_eq_of_hasSum
import Theorems.hex_65.hex_1b.Thm_GroundTheory_Automorphic_GL2Classical_hasSum_qExpansion_cusp
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left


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
theorem _root_.solution (f g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k) (c : ℂ) (n : ℕ) :
    (qExpansion 1 (⇑(g - c • f) : ℍ → ℂ)).coeff n = (qExpansion 1 g).coeff n - c * (qExpansion 1 f).coeff n := by
  refine qExpansion_coeff_eq_of_hasSum (g - c • f)
    (b := fun m => (qExpansion 1 g).coeff m - c * (qExpansion 1 f).coeff m) (fun τ => ?_) n
  have := (hasSum_qExpansion_cusp g τ).sub ((hasSum_qExpansion_cusp f τ).mul_left c)
  have e1 : (fun m => ((qExpansion 1 g).coeff m - c * (qExpansion 1 f).coeff m) * 𝕢₁ (τ : ℂ) ^ m) =
      fun m => (qExpansion 1 g).coeff m * 𝕢₁ (τ : ℂ) ^ m - c * ((qExpansion 1 f).coeff m * 𝕢₁ (τ : ℂ) ^ m) := by
    funext m
    ring
  have e2 : (g - c • f) τ = g τ - c * f τ := rfl
  rw [e1, e2]
  exact this
end GroundTheory.Automorphic.GL2Classical
