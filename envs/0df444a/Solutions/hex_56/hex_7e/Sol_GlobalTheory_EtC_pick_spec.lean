-- Prove2me | solution 1 for GlobalTheory.EtC.pick_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:54:36.380999+00:00
-- url     : https://prove2.me/submissions/9b8b09f9-2fc5-4f4d-93ac-b3b7ed77f379

import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_36.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullHlComp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
namespace GlobalTheory.EtC
theorem _root_.solution {α : Type*} [Zero α] {P : α → Prop} (h : ∃ a, P a) : P (pick P) := by
  unfold pick
  rw [dif_pos h]
  exact h.choose_spec
end GlobalTheory.EtC
