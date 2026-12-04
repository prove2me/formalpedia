-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Symmetrization.descendToCoinvariants_toSym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:20:04.345158+00:00
-- url     : https://prove2.me/submissions/0bf6f6da-1ae2-4d60-956e-a8b466e72da8

import Definitions.hex_27.hex_7d.Def_Formalism_PieriBlockIdeals_IntegralQuotient
import Definitions.hex_f7.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InnerProductFormulaField
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Theorems.hex_ea.hex_08.Thm_Formalism_CohomologicalDescent_Symmetrization_norm_toSym_eq_sum_perm
import Theorems.hex_88.hex_17.Thm_Formalism_CohomologicalDescent_Symmetrization_toSym_perm_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Symmetrization
variable {K R P M : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [DecidableEq R] [DecidableEq P]
  [Fintype R] [Fintype P] {n : ℕ}
namespace Formalism.CohomologicalDescent.Symmetrization
theorem _root_.solution (T : Module.End K (Tens R P M n)) (hT : ∀ σ, Commute (perm K σ) T) (z : Tens R P M n) :
    descendToCoinvariants T (toSym K z) = toSym K (T z) := by
  have hn : ((n.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  unfold descendToCoinvariants
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, norm_toSym_eq_sum_perm, map_sum, map_sum]
  have : ∀ σ : Equiv.Perm (Fin n), toSym K (T (perm K σ z)) = toSym K (T z) := by
    intro σ
    have h4 := congrArg (fun U : Module.End K (Tens R P M n) => U z) (hT σ).eq
    simp only [Module.End.mul_apply] at h4
    rw [← h4, toSym_perm_eq]
  rw [Finset.sum_congr rfl (fun σ _ => this σ)]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul K, smul_smul, inv_mul_cancel₀ hn, one_smul]
end Formalism.CohomologicalDescent.Symmetrization
