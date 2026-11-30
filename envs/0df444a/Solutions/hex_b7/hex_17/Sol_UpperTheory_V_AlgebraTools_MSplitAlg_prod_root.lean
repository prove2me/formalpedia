-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.MSplitAlg.prod_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:25:24.141815+00:00
-- url     : https://prove2.me/submissions/803609cb-f0ac-409d-be58-ee2d4d61e1a9

import Mathlib
import Definitions.hex_c5.hex_d8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MSplitDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
variable {R κ : Type} [CommRing R] (P : κ → R[X]) (n : ℕ)
namespace UpperTheory.V.AlgebraTools
namespace MSplitAlg
theorem _root_.solution (j : κ) :
    ∏ i : Fin n, (X - C (MSplitAlg.root P n j i)) = (P j).map (algebraMap R (MSplitAlg P n)) := by
  have h : (∏ i : Fin n, (X - C (MvPolynomial.X (j, i) : MvPolynomial (κ × Fin n) R)) -
      (P j).map MvPolynomial.C).map (Ideal.Quotient.mk (mSplitIdeal P n)) = 0 := by
    ext k
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨(j, k), rfl⟩
  rw [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_map, sub_eq_zero] at h
  simp only [Polynomial.map_sub, map_X, map_C] at h
  exact h
end MSplitAlg
end UpperTheory.V.AlgebraTools
