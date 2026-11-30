-- Prove2me | solution 1 for compact_unitSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:09:39.592125+00:00
-- url     : https://prove2.me/submissions/7392651f-5162-4ab6-8045-11b18b6dec7c

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma

set_option autoImplicit true
universe u
open scoped unitInterval
theorem _root_.solution : IsCompact UnitSquare := isCompact_univ
