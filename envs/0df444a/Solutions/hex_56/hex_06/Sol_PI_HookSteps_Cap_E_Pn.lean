-- Prove2me | solution 1 for PI.HookSteps.Cap.E_Pn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:48.122098+00:00
-- url     : https://prove2.me/submissions/fe9ba0a7-43b4-49ca-86cc-b64174a278f1

import Definitions.hex_ad.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliDefs
import Definitions.hex_7c.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliAbs
import Theorems.hex_ea.hex_34.Thm_PI_HookSteps_Cap_xw_succ
import Theorems.hex_a1.hex_a7.Thm_PI_HookSteps_Cap_dw_succ
import Theorems.hex_cc.hex_dc.Thm_PI_HookSteps_Cap_sum_fun_succ
import Theorems.hex_e3.hex_85.Thm_PI_HookSteps_Cap_dx_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open PI PI.HookSteps PI.HookSteps.Cap
open Finset
variable {𝒰 : Type} [Ring 𝒰] {I S : Type} [DecidableEq I] [Fintype S] [DecidableEq S]
namespace PI.HookSteps.Cap
theorem _root_.solution (x d : I → S → 𝒰) (hxx : ∀ a s b t, x a s * x b t = x b t * x a s)
    (hdx : ∀ a s b t, d b t * x a s = x a s * d b t + if a = b ∧ s = t then 1 else 0)
    {k : ℕ} (r g : Fin k → I) (a b : I) :
    Eop x d a b * Pn x d r g = Pn x d (Fin.cons a r) (Fin.cons b g) +
      ∑ j, if r j = b then Pn x d (Function.update r j a) g else 0 := by
  have first : Pn x d (Fin.cons a r) (Fin.cons b g) =
      ∑ t, ∑ s : Fin k → S, x a t * xw x r s * (d b t * dw d g s) := by
    unfold Pn
    rw [sum_fun_succ]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [xw_succ, dw_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]
  have second : ∀ j : Fin k, (if r j = b then Pn x d (Function.update r j a) g else 0) =
      ∑ t, ∑ s : Fin k → S,
        (if r j = b ∧ s j = t then xw x (Function.update r j a) s else 0) * dw d g s := by
    intro j
    rw [Finset.sum_comm]
    unfold Pn
    split_ifs with h
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp [h]
    · simp [h]
  have term : ∀ (t : S) (s : Fin k → S), x a t * d b t * (xw x r s * dw d g s) =
      x a t * xw x r s * (d b t * dw d g s) +
      ∑ j, (if r j = b ∧ s j = t then xw x (Function.update r j a) s else 0) * dw d g s := by
    intro t s
    rw [mul_assoc (x a t), ← mul_assoc (d b t), ← mul_assoc (x a t), dx_key x d hxx hdx k r s a b t,
      add_mul, Finset.sum_mul, mul_assoc (x a t * xw x r s)]
  rw [first]
  simp_rw [second]
  unfold Eop Pn
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, term, Finset.sum_add_distrib]
  congr 1
  exact (Finset.sum_congr rfl fun t _ => Finset.sum_comm).trans Finset.sum_comm
end PI.HookSteps.Cap
