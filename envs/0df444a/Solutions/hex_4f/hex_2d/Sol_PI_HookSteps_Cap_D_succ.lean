-- Prove2me | solution 1 for PI.HookSteps.Cap.D_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:28:22.898146+00:00
-- url     : https://prove2.me/submissions/ff5d924d-25ca-4cc7-87c8-5b0a1e183a5c

import Definitions.hex_7c.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliAbs
import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Theorems.hex_02.hex_a9.Thm_PI_HookSteps_Cap_Lw_succ
import Theorems.hex_f3.hex_f3.Thm_PI_HookSteps_Cap_Pn_succ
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
    {k : ℕ} (w g : Fin (k + 1) → I) :
    Lw x d w g - Pn x d w g =
      (Eop x d (w 0) (g 0) + if w 0 = g 0 then (k : 𝒰) else 0) *
        (Lw x d (fun i => w i.succ) (fun i => g i.succ) -
          Pn x d (fun i => w i.succ) (fun i => g i.succ)) +
      (k : ℕ) • (if w 0 = g 0 then Pn x d (fun i => w i.succ) (fun i => g i.succ) else 0) +
      ∑ j : Fin k, if w j.succ = g 0 then
        Pn x d (Function.update (fun i => w i.succ) j (w 0)) (fun i => g i.succ) else 0 := by
  rw [Lw_succ, Pn_succ x d hxx hdx]
  have hc : (if w 0 = g 0 then (k : 𝒰) else 0) * Pn x d (fun i => w i.succ) (fun i => g i.succ) =
      (k : ℕ) • (if w 0 = g 0 then Pn x d (fun i => w i.succ) (fun i => g i.succ) else 0) := by
    split_ifs <;> simp [nsmul_eq_mul]
  rw [mul_sub, add_mul (Eop x d (w 0) (g 0)),
    add_mul (Eop x d (w 0) (g 0)) _ (Pn x d (fun i => w i.succ) (fun i => g i.succ)), hc]
  abel
end PI.HookSteps.Cap
