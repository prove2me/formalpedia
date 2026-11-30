-- Prove2me | solution 1 for Formalism.ExponentWindows.G.third_partner_orders
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:39:38.424889+00:00
-- url     : https://prove2.me/submissions/4b136087-3f41-48e4-8dc2-7c7b92ed6a1d

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open PT
namespace Formalism.ExponentWindows.G
theorem _root_.solution : HeightLeTruncOrder := by
  intro ell j ℓ M g G Sz η h kind b ⟨h1, h2, h3, h4, h5, h6⟩ s hs
  have h7 := h6 s hs
  cases hk : kind s with
  | thin =>
    simp only [HK, ordF]
    split_ifs <;> omega
  | up =>
    obtain ⟨h8, h9⟩ := h7 (by rw [hk]; intro h; cases h)
    simp only [HK, ordF, if_pos h9]
    omega
  | down =>
    obtain ⟨h8, h9⟩ := h7 (by rw [hk]; intro h; cases h)
    simp only [HK, ordF, if_pos h9]
    omega
end Formalism.ExponentWindows.G
