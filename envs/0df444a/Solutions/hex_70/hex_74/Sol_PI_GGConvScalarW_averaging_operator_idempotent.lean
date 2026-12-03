-- Prove2me | solution 1 for PI.GGConvScalarW.averaging_operator_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:02:49.167171+00:00
-- url     : https://prove2.me/submissions/0a606c3d-1650-4b57-a5bc-82990db9d422

import Mathlib
import Definitions.hex_7f.hex_59.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarConvolutionTrace_CardUNeZero
import Definitions.hex_07.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarConvolutionTrace_SuperdiagSgnConj
import Definitions.hex_2e.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarConvolutionTrace_AveragingOperatorIdempotent
import Theorems.hex_c1.hex_f0.Thm_PI_GGConvScalarW_projQ_comp_pi
import Theorems.hex_ce.hex_7b.Thm_PI_GGConvScalarW_sum_boole_uni
import Theorems.hex_10.hex_c8.Thm_PI_GGConvScalarW_cardU_ne_zero
import Theorems.hex_ff.hex_2e.Thm_PI_GGConvScalarW_psiU_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Classical
open PI PI.GGConvScalarW
open Formalism.L2.SG.GGMirabolic
variable {F : Type} [Field F] [Fintype F] {k : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace PI.GGConvScalarW
theorem _root_.solution : QIdem := by
  intro F _ _ k ψ₀ V _ _ π
  have hterm : ∀ x : GL (Fin k) F, projQ ψ₀ π * (psiNat ψ₀ x • π x) =
      (if IsUni k x then (1 : ℂ) else 0) • projQ ψ₀ π := by
    intro x
    by_cases hx : IsUni k x
    · rw [mul_smul_comm, Module.End.mul_eq_comp, projQ_comp_pi ψ₀ π hx, smul_smul, if_pos hx]
      congr 1
      unfold psiNat; rw [if_pos hx]; field_simp [psiU_ne_zero ψ₀ x]
    · unfold psiNat; rw [if_neg hx, if_neg hx, zero_smul, zero_smul, mul_zero]
  rw [← Module.End.mul_eq_comp]
  conv_lhs => rw [show projQ ψ₀ π * projQ ψ₀ π =
    projQ ψ₀ π * (((cardU F k : ℂ))⁻¹ • ∑ x : GL (Fin k) F, psiNat ψ₀ x • π x) from rfl]
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [hterm]
  rw [← Finset.sum_smul, smul_smul, sum_boole_uni, inv_mul_cancel₀ (cardU_ne_zero F k), one_smul]
end PI.GGConvScalarW
