-- Prove2me | solution 1 for GlobalTheory.GLq.ResCuspProd.hcT_left_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:10:45.559209+00:00
-- url     : https://prove2.me/submissions/bf3f54e7-c4a5-40b4-a836-2b39371c574b

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_52.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MackeyFormulaHarishChandraRestrictionInductionStatement
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionTwoBlockCuspidalEqZeroStatement
import Definitions.hex_99.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraRestrictionCuspidalProductSumSubset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.ResCuspProd
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
theorem solution (i a : ℕ) (hi : i = 0) (ψ : Gn g a → ℂ) (hψ : IsClass ψ) (x : Gn g a) :
    hcT i a (fun (_ : Gn g i) v => ψ v) a x = ψ x := by
  subst hi
  unfold hcT
  have hbr : ∀ x : Gn g a, br 0 a (x : Mt g a) = (x : Mt g a) := by
    intro x; ext i j; simp [br, entN]
  have hP : ∀ M : Mt g a, InPar 0 M := fun M i j hj _ => absurd hj (Nat.not_lt_zero _)
  have hT : ∀ z : Gn g a, toG (z : Mt g a) = z := by
    intro z
    unfold toG
    rw [dif_pos z.isUnit]
    exact Units.ext rfl
  simp only [hP, if_true, hbr, hT]
  have hcl : ∀ y : Gn g a, ψ (y⁻¹ * x * y) = ψ x := by
    intro y
    have := hψ x y⁻¹
    rwa [inv_inv] at this
  simp only [hcl,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card (Gn g a) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ]
  field_simp
