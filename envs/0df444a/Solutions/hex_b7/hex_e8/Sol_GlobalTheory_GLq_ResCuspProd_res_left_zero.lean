-- Prove2me | solution 1 for GlobalTheory.GLq.ResCuspProd.res_left_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T15:10:19.253583+00:00
-- url     : https://prove2.me/submissions/319342fc-1c5a-4573-a1fc-f0e32b6c5cf0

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
theorem solution (i n : ℕ) (hi : i = 0) (χ : Gn g n → ℂ) (y₁ : Gn g i) (y₂ : Gn g n) :
    res i n χ y₁ y₂ = χ y₂ := by
  subst hi
  unfold res
  simp only [zero_mul, pow_zero, inv_one, one_mul]
  have hbr : ∀ x : Gn g n, br 0 n (x : Mt g n) = (x : Mt g n) := by
    intro x; ext i j; simp [br, entN]
  rw [Finset.sum_eq_single y₂]
  · rw [if_pos]
    refine ⟨fun i j hj _ => absurd hj (Nat.not_lt_zero _), Matrix.ext (fun i => Fin.elim0 i), hbr _⟩
  · intro x _ hx
    rw [if_neg]
    rintro ⟨-, -, h⟩
    apply hx
    apply Units.ext
    rw [← hbr x, h]
  · intro h; exact absurd (Finset.mem_univ _) h
