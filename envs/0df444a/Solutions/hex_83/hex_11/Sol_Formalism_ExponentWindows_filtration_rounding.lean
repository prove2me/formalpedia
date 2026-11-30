-- Prove2me | solution 1 for Formalism.ExponentWindows.filtration_rounding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:42:39.410658+00:00
-- url     : https://prove2.me/submissions/dc30ce94-077d-47e0-bf43-9722cbdd5f1a

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_cb.hex_8b.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Rounding
import Theorems.hex_41.hex_f2.Thm_Formalism_ExponentWindows_filt_eq_top_of_no_jump_below
import Theorems.hex_30.hex_32.Thm_Formalism_ExponentWindows_filt_eq_bot_of_no_jump_above
import Theorems.hex_71.hex_07.Thm_Formalism_ExponentWindows_filt_eq_of_no_jump_between

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {K D : Type} [Field K] [AddCommGroup D] [Module K D]
namespace Formalism.ExponentWindows
theorem _root_.solution : Rounding := by
  unfold Rounding
  intro K D _ _ _ Fil G S η g b hF hG hS hη hGg hSg hηg hgb
  simp only [IsFilt, NbThin, NbUp, NbDown] at hF ⊢
  obtain ⟨hA, ⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := hF
  refine ⟨fun hj i => ?_, fun hj i => ?_, fun hj i => ?_⟩
  · have top : ∀ u, u ≤ -G → Fil u = ⊤ :=
      filt_eq_top_of_no_jump_below Fil hA lo hlo (-G)
        (fun u hu => by_contra fun hne => by have := hj u hne; omega)
    have bot : ∀ u, G + 1 ≤ u → Fil u = ⊥ :=
      filt_eq_bot_of_no_jump_above Fil hA hi hhi (G + 1)
        (fun u hu => by_contra fun hne => by have := hj u hne; omega)
    constructor
    · split_ifs with h1
      · exact bot_le
      · rw [top (-i) (by omega)]
    · split_ifs with h1
      · rw [bot (-i) (by omega)]
      · exact le_top
  · have top : ∀ u, u ≤ -η → Fil u = ⊤ :=
      filt_eq_top_of_no_jump_below Fil hA lo hlo (-η)
        (fun u hu => by_contra fun hne => by have := hj u hne; omega)
    have bot : ∀ u, b + S + 1 ≤ u → Fil u = ⊥ :=
      filt_eq_bot_of_no_jump_above Fil hA hi hhi (b + S + 1)
        (fun u hu => by_contra fun hne => by have := hj u hne; omega)
    have mid : ∀ u, η + 1 ≤ u → u ≤ b → Fil u = Fil b :=
      filt_eq_of_no_jump_between Fil (η + 1) b
        (fun u hu hu' => by_contra fun hne => by have := hj u hne; omega)
    constructor
    · split_ifs with h1 h2
      · exact bot_le
      · exact hA (show -i ≤ b by omega)
      · rw [top (-i) (by omega)]
    · split_ifs with h1 h2
      · rw [bot (-i) (by omega)]
      · rcases le_or_gt b (-i) with h3 | h3
        · exact hA h3
        · rw [mid (-i) (by omega) (by omega)]
      · exact le_top
  · have top : ∀ u, u ≤ -b - S → Fil u = ⊤ :=
      filt_eq_top_of_no_jump_below Fil hA lo hlo (-b - S)
        (fun u hu => by_contra fun hne => by have := hj u hne; omega)
    have bot : ∀ u, η + 1 ≤ u → Fil u = ⊥ :=
      filt_eq_bot_of_no_jump_above Fil hA hi hhi (η + 1)
        (fun u hu => by_contra fun hne => by have := hj u hne; omega)
    have mid : ∀ u, -b + 1 ≤ u → u ≤ -η → Fil u = Fil (-η) :=
      filt_eq_of_no_jump_between Fil (-b + 1) (-η)
        (fun u hu hu' => by_contra fun hne => by have := hj u hne; omega)
    constructor
    · split_ifs with h1 h2
      · exact bot_le
      · exact hA (show -i ≤ -η by omega)
      · rw [top (-i) (by omega)]
    · split_ifs with h1 h2
      · rw [bot (-i) (by omega)]
      · rcases le_or_gt (-η) (-i) with h3 | h3
        · exact hA h3
        · rw [mid (-i) (by omega) (by omega)]
      · exact le_top
end Formalism.ExponentWindows
