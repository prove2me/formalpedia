-- Prove2me | solution 1 for Nikodym.LowerBound.hilbert_eventually_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:59:01.323001+00:00
-- url     : https://prove2.me/submissions/1cd1ea3d-9957-4059-8a91-583b903fde3f

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_29.hex_8a.Thm_Nikodym_LowerBound_EventuallyPoly_congr
import Theorems.hex_6f.hex_d6.Thm_Nikodym_LowerBound_EventuallyPoly_partialSum
import Theorems.hex_c5.hex_85.Thm_Nikodym_LowerBound_layerCard_eventually_polynomial
import Theorems.hex_b3.hex_79.Thm_Nikodym_LowerBound_hilbert_eq_sum_layerCard
import Theorems.hex_56.hex_19.Thm_Nikodym_LowerBound_standardSet_downClosed


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
variable {K : Type*} [Field K] {d : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    ∃ p : Polynomial ℚ, ∀ᶠ t : ℕ in atTop, (hilbert I t : ℚ) = p.eval (t : ℚ) := by
  have h := (layerCard_eventually_polynomial (standardSet I) (standardSet_downClosed I)).partialSum
  refine h.congr (Eventually.of_forall fun t ↦ ?_)
  rw [hilbert_eq_sum_layerCard, Nat.cast_sum]
end Nikodym.LowerBound
