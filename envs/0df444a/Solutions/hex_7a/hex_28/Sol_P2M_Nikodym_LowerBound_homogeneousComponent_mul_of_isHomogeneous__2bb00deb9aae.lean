-- Prove2me | solution 1 for P2M_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous__2bb00deb9aae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:02:30.067267+00:00
-- url     : https://prove2.me/submissions/072d94f1-38be-427c-9c5e-f27904151977

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_9c.hex_49.Thm_Nikodym_LowerBound_homogeneousComponent_mul_of_isHomogeneous

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {F : MvPolynomial σ K} {m : ℕ}
    (hF : F.IsHomogeneous m) (n : ℕ) (G : MvPolynomial σ K) :
    homogeneousComponent (n + m) (G * F) = homogeneousComponent n G * F := by
  rw [mul_comm, add_comm, homogeneousComponent_mul_of_isHomogeneous hF, mul_comm]
end Nikodym.LowerBound
