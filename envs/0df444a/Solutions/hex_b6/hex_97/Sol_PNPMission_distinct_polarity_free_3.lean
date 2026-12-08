-- Prove2me | solution 3 for PNPMission.distinct_polarity_free
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:45:17.093115+00:00
-- url     : https://prove2.me/submissions/775a31c2-8ebe-4e6d-b6a4-4993d1f8444e

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics
theorem solution {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔ Distinct ((x, t₁), (y, t₂), (z, t₃)) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Distinct; first | tauto | simp_all | grind | aesop)
