-- Prove2me | solution 1 for PalomarSnapshot.vandermonde
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:13:55.996915+00:00
-- url     : https://prove2.me/submissions/192b9138-3fe2-433a-862b-24e3d56517aa

import Definitions.hex_e2.hex_25.Def_Pochhammer
import Definitions.hex_fd.hex_23.Def_SeveralComplexVariables
import Definitions.hex_2d.hex_f1.Def_StdSimplexMeasure
import Definitions.hex_d5.hex_75.Def_Dirichlet
import Definitions.hex_1c.hex_bd.Def_Carlson
import Definitions.hex_66.hex_31.Def_PalomarSnapshot_Solution
import Theorems.hex_92.hex_a7.Thm_ascPochhammer_eval_add


set_option autoImplicit true
open Complex MeasureTheory Set
open scoped Classical Topology Matrix
noncomputable section
open PalomarSnapshot
variable {ι : Type*} [Fintype ι]
namespace PalomarSnapshot
theorem _root_.solution {A : Type*} [CommSemiring A] (r s : A) (n : ℕ) :
    (ascPochhammer A n).eval (r + s) =
      ∑ ij ∈ Finset.antidiagonal n, (n.choose ij.1 : A) *
        ((ascPochhammer A ij.1).eval r * (ascPochhammer A ij.2).eval s) := by
  exact ascPochhammer_eval_add r s n
end PalomarSnapshot
