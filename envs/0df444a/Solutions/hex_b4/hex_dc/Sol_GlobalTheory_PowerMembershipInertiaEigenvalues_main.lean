-- Prove2me | solution 1 for GlobalTheory.PowerMembershipInertiaEigenvalues.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:46:20.360384+00:00
-- url     : https://prove2.me/submissions/68b77da4-905f-49bb-8262-a3b686c1bcca

import Mathlib
import Definitions.hex_f9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisBis
import Theorems.hex_e9.hex_d0.Thm_GlobalTheory_PowerMembershipInertiaEigenvalues_pow_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PowerMembershipInertiaEigenvalues
namespace GlobalTheory.PowerMembershipInertiaEigenvalues
theorem _root_.solution : ∀ {k U : Type} [inst : Field k] [inst_1 : AddCommGroup U] [inst_2 : Module k U] (T : Module.End k U) (Q : Submodule k U), (∀ y ∈ Q, (T : U → U) y ∈ Q) → ∀ (p : Polynomial k), ∀ y ∈ Q, ((Polynomial.aeval T : Polynomial k → Module.End k U) p : U → U) y ∈ Q := by
  intro k U _ _ _ T Q hT p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro y hy
    simp only [map_add, LinearMap.add_apply]
    exact Q.add_mem (hp y hy) (hq y hy)
  | monomial n a =>
    intro y hy
    rw [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply]
    exact Q.smul_mem a (pow_mem T Q hT n y hy)
end GlobalTheory.PowerMembershipInertiaEigenvalues
