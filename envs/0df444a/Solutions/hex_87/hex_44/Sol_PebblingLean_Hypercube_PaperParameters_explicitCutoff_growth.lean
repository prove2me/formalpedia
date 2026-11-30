-- Prove2me | solution 1 for PebblingLean.Hypercube.PaperParameters.explicitCutoff_growth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T06:13:04.083243+00:00
-- url     : https://prove2.me/submissions/de9e7097-fdb8-4f0b-985c-852f9d59da79

module
public import Definitions.hex_fe.hex_01.Def_LeanPool_PebblingLean_UpperBoundLoss
public import Definitions.hex_3c.hex_8b.Def_LeanPool_PebblingLean_LowerBound
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Definitions.hex_98.hex_48.Def_LeanPool_PebblingLean_UpperBoundParameters

set_option autoImplicit true
@[expose] public section
public section
open PebblingLean
open PebblingLean.Hypercube
open PebblingLean.Hypercube.PaperParameters
namespace PebblingLean.Hypercube.PaperParameters
theorem _root_.solution : 58 ≤ explicitCutoff := by
  norm_num [explicitCutoff]
end PebblingLean.Hypercube.PaperParameters
