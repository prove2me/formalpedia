-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:03:11.511016+00:00
-- url     : https://prove2.me/submissions/3de98228-f92e-4ca7-a922-7bd207b58c9d

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Mathlib.Tactic


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
theorem _root_.solution {A B : Ideal (MvPolynomial σ K)} (h : A ≤ B) (t : ℕ) :
    (homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K B).toLinearMap =
      ((homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K A).toLinearMap).map
        (Ideal.Quotient.factorₐ K h).toLinearMap  := by
  rw [← Submodule.map_comp]
  congr 1



