-- Prove2me | solution 1 for Nikodym.Scaffold.trace_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:06:33.753116+00:00
-- url     : https://prove2.me/submissions/d1cbcc39-95fb-4cb7-814f-826441dad6d0

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution (x y : R) : trace σ (x * y) = trace σ (y * x) := by
  rw [mul_comm]
end Nikodym.Scaffold
