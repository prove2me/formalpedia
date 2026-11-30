-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.path_eigen_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:53.872161+00:00
-- url     : https://prove2.me/submissions/63802b98-88cb-415e-8cb5-a54d19b7556a

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_bc.hex_86.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_casimir_jucys_murphy_holds
import Theorems.hex_d5.hex_92.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_coeff_list_prod_X_sub_C_apply_eigen
import Theorems.hex_90.hex_71.Thm_Formalism_CohomologicalDescent_Symmetrization_casimir_content_holds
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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : PathEigen := by
  intro K P M q _ _ _ _ _ EM n κ ρ hstep z hz
  have hx : ∀ j : Fin n, xJM K EM j z = (((κ j.val (ρ j) : ℤ) - ((ρ j).val : ℤ) : ℤ) : K) • z := by
    intro j
    have h1 := congrArg (fun T : Module.End K (Tens (Fin q) P M n) => T z) (casimir_jucys_murphy_holds K (Fin q) P M EM n j)
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
      Fintype.card_fin] at h1
    rw [hz (j.val + 1) j.2, hz j.val j.2.le, hstep j, ← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K] at h1
    have h2 := casimir_content_holds q (fun b => (κ j.val b : ℤ)) (ρ j)
    have h3 : casVal (κ j.val + Pi.single (ρ j) 1) - casVal (κ j.val) - (q : ℤ) =
        2 * ((κ j.val (ρ j) : ℤ) - ((ρ j).val : ℤ)) := by
      unfold casVal
      simp only [Pi.add_apply, Pi.single_apply, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact h2
    have e2 : ((casVal (κ j.val + Pi.single (ρ j) 1) : ℤ) : K) - ((casVal (κ j.val) : ℤ) : K) - (q : K) =
        2 * (((κ j.val (ρ j) : ℤ) - ((ρ j).val : ℤ) : ℤ) : K) := by
      have := congrArg (Int.cast : ℤ → K) h3
      push_cast at this ⊢
      exact this
    have e1 : ((2 : ℕ) : K) • xJM K EM j z = (((casVal (κ j.val + Pi.single (ρ j) 1) : ℤ) : K) -
        ((casVal (κ j.val) : ℤ) : K) - (q : K)) • z := by
      rw [sub_smul, sub_smul, h1, add_sub_cancel_right]
    rw [e2, mul_smul, Nat.cast_two] at e1
    exact smul_right_injective _ (two_ne_zero (α := K)) e1
  refine ⟨hx, fun a => ?_⟩
  have := coeff_list_prod_X_sub_C_apply_eigen z n (fun j => xJM K EM j) (fun j => (κ j.val (ρ j) : ℤ) - ((ρ j).val : ℤ)) hx a
  rw [List.prod_ofFn] at this
  exact this
end Formalism.CohomologicalDescent.BinaryFormsExample
