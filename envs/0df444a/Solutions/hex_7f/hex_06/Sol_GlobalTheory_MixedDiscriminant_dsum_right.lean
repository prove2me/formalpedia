-- Prove2me | solution 1 for GlobalTheory.MixedDiscriminant.dsum_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:30:32.315465+00:00
-- url     : https://prove2.me/submissions/3f004db3-15af-4124-ae08-32371802234c

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_23.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantExpansionBound
import Theorems.hex_d2.hex_cc.Thm_GlobalTheory_MixedDiscriminant_alt_sum_change
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix GlobalTheory.HermFrame
open scoped ComplexOrder ComplexConjugate
open GlobalTheory GlobalTheory.MixedDiscriminant
variable {n : ℕ}
namespace GlobalTheory.MixedDiscriminant
theorem _root_.solution {J : Type} [Fintype J] (π : J → Equiv.Perm (Fin n))
    (c d : J → Fin n → Fin n → Fin n → ℂ) (Q : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ j k b i, c j k b i = ∑ a, Q a i * d j k b a) : dsum π c = Q.det * dsum π d := by
  have e : ∀ c : J → Fin n → Fin n → Fin n → ℂ, dsum π c =
      ∑ s : Equiv.Perm (Fin n), ∑ j, ((Equiv.Perm.sign s : ℤ) : ℂ) *
        ∑ t : Equiv.Perm (Fin n), ((Equiv.Perm.sign t : ℤ) : ℂ) *
          ∏ k, c j k (s k) (t (π j k)) := by
    intro c
    rw [dsum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
    simp only [Units.val_mul, Int.cast_mul]; ring
  rw [e, e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := alt_sum_change (of fun i k => c j k (s k) i) (of fun i k => d j k (s k) i)
    Q (π j) (fun i k => h j k _ i)
  simp only [of_apply] at this
  rw [this]; ring
end GlobalTheory.MixedDiscriminant
