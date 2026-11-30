-- Prove2me | solution 1 for Formalism.ExponentWindows.lam_eq_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T19:33:27.192542+00:00
-- url     : https://prove2.me/submissions/3eb9fe79-25bd-4ee7-b7ba-c55b50d134b4

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
namespace Formalism.ExponentWindows
theorem _root_.solution {O : Type} [CommRing O] (p : ℕ → PowerSeries O) (H : ℕ → ℕ) (ell s : ℕ)
    (hs : s < ell) :
    abelian₂ p H ell = p s ^ H s * ∏ t ∈ (Finset.range ell).erase s, p t ^ H t := by
  unfold abelian₂
  rw [← Finset.mul_prod_erase (Finset.range ell) (fun t => p t ^ H t) (Finset.mem_range.mpr hs)]
end Formalism.ExponentWindows
