-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftPreimageComplEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:32:39.217918+00:00
-- url     : https://prove2.me/submissions/9c663faf-313a-49b6-9ee0-f39f7d949865

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' Sᶜ = (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S)ᶜ)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
