-- Prove2me | solution 2 for Formalism.IndefR.Fin.Four.mem_smulSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:39:29.334526+00:00
-- url     : https://prove2.me/submissions/24c8d286-a53a-4667-9627-c1de398418c4

import Mathlib
import Definitions.hex_3c.hex_2d.Def_Lemmata_MiscLemmasC_Imports
import Definitions.hex_af.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SmulSubMulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Finset
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Four
variable {W : Type*} [AddCommGroup W]
theorem solution {k : ℕ} {H : AddSubgroup W} {x : W} : x ∈ smulSub k H ↔ ∃ u ∈ H, k • u = x := by 
  exact Iff.rfl
