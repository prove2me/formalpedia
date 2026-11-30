-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.span_pair_mono_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:47:20.295649+00:00
-- url     : https://prove2.me/submissions/ecd9dc39-92e7-4598-8739-94eb94c992c7

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs
open Formalism.BasicNotions
variable {R : Type} [CommRing R]
namespace Formalism.MainNotions.CrystallineLiftingInputs
theorem _root_.solution {a a' f x : R} (h : a' ∣ a) (hx : x ∈ Ideal.span {a, f}) :
    x ∈ Ideal.span {a', f} := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨r, s, rfl⟩ := Ideal.mem_span_pair.1 hx
  exact Ideal.mem_span_pair.2 ⟨r * c, s, by ring⟩
end Formalism.MainNotions.CrystallineLiftingInputs
