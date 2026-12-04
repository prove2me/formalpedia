-- Prove2me | solution 1 for PI.HwFix.Line.vanish_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:30:28.714135+00:00
-- url     : https://prove2.me/submissions/4ecb6786-9581-4051-af09-9f32c40aefde

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Theorems.hex_9c.hex_44.Thm_PI_HwFix_Line_eval_spec
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution [DecidableEq ι] (e : ι → MvPolynomial (Fin n × Fin n) ℂ) (p : ι → Fin n × Fin n → ℂ)
    (hp : ∀ τ, eval (p τ) (e τ) ≠ 0) (Q : Pol ℂ ι n)
    (hQ : ∀ τ y, ∃ c : ℂ, spec τ y Q = c • e τ) (h0 : eval (fun v => p v.1 v.2) Q = 0) : Q = 0 := by
  have hS : ∀ S : Finset ι, ∀ x : ι × Fin n × Fin n → ℂ, (∀ v : ι × Fin n × Fin n, v.1 ∉ S → x v = p v.1 v.2) →
      eval x Q = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      have : x = fun v => p v.1 v.2 := funext fun v => hx v (by simp)
      rw [this, h0]
    | insert τ S hτ ih =>
      intro x hx
      obtain ⟨c, hc⟩ := hQ τ x
      have h1 : eval (fun w => x (τ, w)) (spec τ x Q) = eval x Q := by
        rw [eval_spec]
        apply congrArg (fun z => eval z Q)
        funext v
        split_ifs with h
        · obtain ⟨σ, w⟩ := v
          simp only at h
          subst h
          rfl
        · rfl
      have h2 : eval (p τ) (spec τ x Q) = 0 := by
        rw [eval_spec]
        apply ih
        intro v hv
        split_ifs with h
        · rw [h]
        · exact hx v (by simp [Finset.mem_insert, h, hv])
      rw [hc, MvPolynomial.smul_eval] at h1 h2
      have hc0 : c = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h (hp τ)
      rw [← h1, hc0, zero_mul]
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  exact hS Finset.univ x (by simp)
end PI.HwFix.Line
