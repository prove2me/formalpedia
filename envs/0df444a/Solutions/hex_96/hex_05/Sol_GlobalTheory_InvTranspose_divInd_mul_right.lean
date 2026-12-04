-- Prove2me | solution 1 for GlobalTheory.InvTranspose.divInd_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:19:44.014493+00:00
-- url     : https://prove2.me/submissions/3b757536-b6a3-45f2-b889-bd44608548a6

import Mathlib
import Definitions.hex_f3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisOfRegularForms
import Definitions.hex_74.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionDualLabel
import Theorems.hex_9b.hex_a7.Thm_GlobalTheory_InvTranspose_hasDiv_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField Formalism.UG Formalism.IndefR.Mult GlobalTheory.SphPar Polynomial
open GlobalTheory GlobalTheory.InvTranspose
variable {L : Type} [Field L] {n : ℕ}
variable [Valued L (WithZero (Multiplicative ℤ))]
namespace GlobalTheory.InvTranspose
theorem _root_.solution (O : Subring L) (d : List ℤ) (g k : GL (Fin n) L) (hk : k ∈ GLint (Fin n) O) :
    divInd O d (g * k) = divInd O d g := by
  unfold divInd
  by_cases h : HasDiv O d g
  · rw [Set.indicator_of_mem (s := {g | HasDiv O d g}) h,
      Set.indicator_of_mem (s := {g | HasDiv O d g}) (hasDiv_mul_right hk h)]
    rfl
  · rw [Set.indicator_of_notMem (s := {g | HasDiv O d g}) h,
      Set.indicator_of_notMem (s := {g | HasDiv O d g})]
    intro h'
    have := hasDiv_mul_right (inv_mem hk) h'
    rw [mul_inv_cancel_right] at this
    exact h this
end GlobalTheory.InvTranspose
