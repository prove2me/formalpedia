-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.textWord_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:37:35.941146+00:00
-- url     : https://prove2.me/submissions/68e0b399-b7c9-45ce-bd52-1af6311af033

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Theorems.hex_9d.hex_4d.Thm_Formalism_MainNotions_WachCoordinates_kdOf_up
import Theorems.hex_60.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_kdOf_down
import Theorems.hex_c4.hex_ea.Thm_Formalism_MainNotions_WachCoordinates_two_thick

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution {n : ℕ} (l a₀ : ℕ) {ty : ZMod n → LT} {cuts : Finset (ZMod n)}
    {arcLen : ZMod n → ℕ} (hT : ThickLe2 ty cuts arcLen) (hW : WordOK l a₀ ty cuts arcLen)
    (c : ZMod n) (hc : c ∈ cuts) :
    Formalism.ExponentWindows.E.TextWord l (arcLen c) a₀ (Formalism.ExponentWindows.E.sizeAt (bbOf ty) c)
      (Formalism.ExponentWindows.E.kindAt (kdOf ty) c) := by
  refine ⟨two_thick (hT c hc), fun s₀ s₁ h01 h1 => ⟨fun hd hu => ?_, fun hu hd => ?_⟩⟩
  · exact (hW c hc s₀ s₁ h01 h1 _ _).1 (kdOf_down hd) (kdOf_up hu)
  · exact (hW c hc s₀ s₁ h01 h1 _ _).2 (kdOf_up hu) (kdOf_down hd)
end Formalism.MainNotions.WachCoordinates
