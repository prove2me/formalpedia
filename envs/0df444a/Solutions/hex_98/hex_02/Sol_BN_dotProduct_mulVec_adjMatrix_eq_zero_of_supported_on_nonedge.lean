-- Prove2me | solution 1 for BN.dotProduct_mulVec_adjMatrix_eq_zero_of_supported_on_nonedge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:40:33.600762+00:00
-- url     : https://prove2.me/submissions/84d1b1cd-7073-4883-903d-772e46d6d71f

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Theorems.hex_ae.hex_d4.Thm_BN_adjMatrix_eq_zero_on_nonedge_pair
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
attribute [local simp] BN.posPart_apply



set_option autoImplicit true
open BN
open Matrix Module WithLp
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace BN
theorem _root_.solution
    {i j : V} (hij : i ≠ j) (hna : ¬ G.Adj i j) {x : V → ℝ}
    (hx : ∀ v, v ∉ ({i, j} : Finset V) → x v = 0) :
    x ⬝ᵥ G.adjMatrix ℝ *ᵥ x = 0 := by
  rw [dot_mulVec_eq_sum_sum]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : a ∈ ({i, j} : Finset V)
  · by_cases hb : b ∈ ({i, j} : Finset V)
    · rw [adjMatrix_eq_zero_on_nonedge_pair G hij hna hb ha]
      simp
    · simp [hx b hb]
  · simp [hx a ha]
end BN
