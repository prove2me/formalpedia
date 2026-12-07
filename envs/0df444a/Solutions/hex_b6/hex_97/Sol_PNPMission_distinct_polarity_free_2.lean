-- Prove2me | solution 2 for PNPMission.distinct_polarity_free
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:33:40.013337+00:00
-- url     : https://prove2.me/submissions/8d03523e-75cb-439e-a9bf-5c57efbd917d

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics
theorem solution {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔ Distinct ((x, t₁), (y, t₂), (z, t₃)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
