-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv.conv_lead
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:13:32.027533+00:00
-- url     : https://prove2.me/submissions/11211a8c-dfb4-4721-984d-520c8f2b64ec

import Mathlib
import Definitions.hex_6d.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_ConvEqSum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv
variable {L M : Type} [Field L] [AddCommGroup M] [Module L M]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv
theorem _root_.solution (g : PowerSeries L) (f : ℤ → M) (m : ℤ) (hf : ∀ k < m, f k = 0) (e : ℕ)
    (hg : ∀ j < e, PowerSeries.coeff j g = 0) :
    conv g f (m + e) = PowerSeries.coeff e g • f m := by
  unfold conv
  rw [finsum_eq_single _ e]
  · rw [add_sub_cancel_right]
  · intro j hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hg j h, zero_smul]
    · rw [hf _ (by omega), smul_zero]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Conv
