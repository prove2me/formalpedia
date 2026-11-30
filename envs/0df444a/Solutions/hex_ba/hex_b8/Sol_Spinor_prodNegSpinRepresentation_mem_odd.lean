-- Prove2me | solution 1 for Spinor.prodNegSpinRepresentation_mem_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:38:52.86165+00:00
-- url     : https://prove2.me/submissions/6d94e851-45dd-4fd1-bc85-c5379dccec5d

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {g : spinGroup (Q.prod <| -Q)} {x : prodNegSpinorModule (K := K) (V := V)}
    (hx : x ∈ oddProdNegSpinorModule (K := K) (V := V)) :
    prodNegSpinRepresentation (K := K) (V := V) Q hQ g x ∈
      oddProdNegSpinorModule (K := K) (V := V) := by
  exact HyperbolicPresentation.spinRepresentation_mem_odd
    (K := K) (Q := ((Q.prod <| -Q) : QuadraticForm K (V × V)))
    (P := prodNegPresentation (K := K) (V := V) Q hQ) hx
end Spinor
