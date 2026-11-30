-- Prove2me | solution 1 for Gleason.conj_invSqrtTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:47:32.106118+00:00
-- url     : https://prove2.me/submissions/227c4058-cbbb-4d6f-8f55-0b7dea8ef508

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
theorem _root_.solution : conj invSqrtTwo = invSqrtTwo := Complex.conj_ofReal _
end Gleason
