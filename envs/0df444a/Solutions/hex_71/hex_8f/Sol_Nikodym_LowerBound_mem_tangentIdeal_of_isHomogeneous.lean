-- Prove2me | solution 1 for Nikodym.LowerBound.mem_tangentIdeal_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:54:29.502863+00:00
-- url     : https://prove2.me/submissions/3d7b01b0-e4d3-41a8-ae5f-f405cb877e06

import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_5a.hex_aa.Def_Nikodym_LowerBound_Algebra_LocalParameters

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
open scoped Pointwise
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
namespace Nikodym.LowerBound
theorem _root_.solution {n : ℕ} {F : MvPolynomial (Fin d) K}
    (hF : F.IsHomogeneous n) (h : F ∈ I ⊔ idealOfVars (Fin d) K ^ (n + 1)) :
    F ∈ tangentIdeal I :=
  Ideal.subset_span ⟨n, hF, h⟩
end Nikodym.LowerBound
