-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Key.Chi.row_inl_of_col_inr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T13:16:49.379804+00:00
-- url     : https://prove2.me/submissions/4f05e5cb-0523-4834-9eca-bdaf392890e4

import Definitions.hex_83.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_SpGenStatement
import Definitions.hex_7a.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenBase
import Theorems.hex_a9.hex_d9.Thm_ReciprocityTheory_ChartRestriction_G_Key_Chi_mul_col_of_unit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Key ReciprocityTheory.ChartRestriction.G.Key.Chi
variable {g : ℕ}
namespace ReciprocityTheory.ChartRestriction.G.Key.Chi
theorem _root_.solution {M : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
    (hM : M ∈ symplecticGroup (Fin g) ℤ) {i : Fin g}
    (h : ∀ r, M r (Sum.inr i) = (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) r (Sum.inr i))
    (q : Fin g ⊕ Fin g) :
    M (Sum.inl i) q = (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) (Sum.inl i) q := by

  have h1 : Mᵀ * J (Fin g) ℤ * M = J (Fin g) ℤ := SymplecticGroup.mem_iff'.mp hM
  have h2 := congrFun (congrFun h1 q) (Sum.inr i)
  rw [mul_col_of_unit h, Matrix.mul_apply] at h2
  have hJ : ∀ r, J (Fin g) ℤ r (Sum.inr i) = if r = Sum.inl i then -1 else 0 := by
    intro r
    rcases r with r | r <;> by_cases hri : r = i <;> simp [Matrix.J, Matrix.one_apply, hri]
  simp_rw [hJ, Matrix.transpose_apply] at h2
  simp only [mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h2
  rw [Matrix.one_apply]
  by_cases hq : q = Sum.inl i
  · subst hq
    rw [if_pos rfl] at h2
    simp only [if_true]
    linarith
  · rw [if_neg hq] at h2
    rw [if_neg (Ne.symm hq)]
    linarith
end ReciprocityTheory.ChartRestriction.G.Key.Chi
