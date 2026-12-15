-- Prove2me | solution 1 for Plasma.chromaticCardinal_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:01:50.346866+00:00
-- url     : https://prove2.me/submissions/b046a1cb-6e10-4074-b1f2-a199e220af3d

import Mathlib
import Definitions.hex_f8.hex_44.Def_E111_Bridge

universe u 

open Filter Cardinal SimpleGraph Set
open scoped Cardinal
open Plasma
theorem solution {V : Type u} (G : SimpleGraph V) :
    chromaticCardinal G = FC.chromaticCardinal G := by
  unfold chromaticCardinal FC.chromaticCardinal
  congr 1
  ext κ
  constructor
  · rintro ⟨α, hα, hc⟩
    exact ⟨α, hα, hc⟩
  · rintro ⟨α, hα, hc⟩
    exact ⟨α, hα, hc⟩
