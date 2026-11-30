-- Prove2me | solution 1 for Nikodym.LowerBound.EventuallyPoly.const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:51:37.898394+00:00
-- url     : https://prove2.me/submissions/4531202d-7efb-4bd8-a1e9-0460155d0638

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
open Nikodym.LowerBound.EventuallyPoly
namespace Nikodym.LowerBound.EventuallyPoly
theorem _root_.solution (c : ℚ) : EventuallyPoly (fun _ ↦ c) :=
  ⟨C c, Eventually.of_forall fun _ ↦ (eval_C).symm⟩
end Nikodym.LowerBound.EventuallyPoly
