-- Prove2me | solution 1 for Nikodym.LowerBound.isHomogeneous_aeval_of_forall_isHomogeneous_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:02:44.846075+00:00
-- url     : https://prove2.me/submissions/744e457f-9284-4dbc-9d64-43cbe7ada696

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)} {s : ℕ} {y : Fin s → MvPolynomial (Fin d) K}
namespace Nikodym.LowerBound
theorem _root_.solution (hy : ∀ i, (y i).IsHomogeneous 1)
    {n : ℕ} {G : MvPolynomial (Fin s) K} (hG : G.IsHomogeneous n) :
    (aeval y G).IsHomogeneous n := by
  have := hG.aeval y hy
  rwa [one_mul] at this
end Nikodym.LowerBound
