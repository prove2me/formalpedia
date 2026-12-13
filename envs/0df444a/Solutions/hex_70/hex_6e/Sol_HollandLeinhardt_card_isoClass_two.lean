-- Prove2me | solution 1 for HollandLeinhardt.card_isoClass_two
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:41:21.606558+00:00
-- url     : https://prove2.me/submissions/c5d1ff18-afa7-4247-8876-8121fecebff1

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
theorem solution : Fintype.card (IsoClass 2) = 3 := by decide
