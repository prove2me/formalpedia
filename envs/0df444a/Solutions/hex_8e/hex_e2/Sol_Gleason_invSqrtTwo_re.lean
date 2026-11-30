-- Prove2me | solution 1 for Gleason.invSqrtTwo_re
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:47:33.94071+00:00
-- url     : https://prove2.me/submissions/3c3155ce-e303-45dd-9432-54cf2c10d22f

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction

set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
namespace Gleason
theorem _root_.solution : invSqrtTwo.re = (Real.sqrt 2)⁻¹ := rfl
end Gleason
