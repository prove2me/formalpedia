-- Prove2me | solution 1 for BN.bddBelow_rayleighOnSpanPair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:12.285793+00:00
-- url     : https://prove2.me/submissions/52d2f783-af5b-4f88-b5bc-ac1421e142f7

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}
namespace BN
theorem _root_.solution {i j : n} :
    BddBelow (rayleighOnSpanPair A i j) := by
  refine ⟨-∑ a, ∑ b, |A a b|, ?_⟩
  rintro _ ⟨x, -, hx, rfl⟩
  have hx1 : ∀ k, |x k| ≤ 1 := fun k => by
    have : x k ^ 2 ≤ 1 :=
      (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_eq hx
    exact (sq_le_one_iff_abs_le_one (a := x k)).1 this
  have habs : |x ⬝ᵥ A *ᵥ x| ≤ ∑ a, ∑ b, |A a b| := by
    rw [dot_mulVec_eq_sum_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [abs_mul, abs_mul]
    calc
      |x a| * |A a b| * |x b| ≤ 1 * |A a b| * 1 := by gcongr <;> apply hx1
      _ = |A a b| := by simp
  exact neg_le_of_abs_le habs
end BN
