-- Prove2me | solution 2 for P2M_Nikodym_LowerBound_map_mk__eq_map_factor_478a15b2839a
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:24:28.367239+00:00
-- url     : https://prove2.me/submissions/67872963-45c0-43a8-8b0b-c9ff21218ee7

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {A B : Ideal (MvPolynomial σ K)} (h : A ≤ B) (t : ℕ) :
    (homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K B).toLinearMap =
      ((homogeneousSubmodule σ K t).map (Ideal.Quotient.mkₐ K A).toLinearMap).map
        (Ideal.Quotient.factorₐ K h).toLinearMap := by
  rw [← Submodule.map_comp]
  congr 1
end Nikodym.LowerBound
