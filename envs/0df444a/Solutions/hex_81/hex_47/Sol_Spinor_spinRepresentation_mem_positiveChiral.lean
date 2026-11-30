-- Prove2me | solution 1 for Spinor.spinRepresentation_mem_positiveChiral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:26:54.476695+00:00
-- url     : https://prove2.me/submissions/8918fb33-b640-487a-895c-f3f101ca4593

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Definitions.hex_f6.hex_06.Def_Spinor_Chiral

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution {x : spinGroup Q}
    {v : SpinorModule (R := R) (M := M) Q}
    (hv : v ∈ positiveChiral (R := R) (M := M) Q) :
    spinRepresentation Q x v ∈ positiveChiral (R := R) (M := M) Q := by
  exact spinRepresentation_mem_chiralSubmodule (Q := Q) (i := 0) hv
end Spinor
