-- Prove2me | solution 1 for Formalism.ExponentWindows.dvd_of_levelRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T19:36:15.459708+00:00
-- url     : https://prove2.me/submissions/7dda5844-41d4-407d-80e5-3e6f5e31e5e8

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (P L Y : PowerSeries O) (δ : O) (N k : ℕ) (hPL : P ∣ L)
    (hs : IsSat ϖ P) (h : P ∣ C (ϖ ^ N) * (C (ϖ ^ k) * Y - L * C δ)) : P ∣ Y := by
  apply hs (N + k) Y
  have e : C (ϖ ^ (N + k)) * Y = C (ϖ ^ N) * (C (ϖ ^ k) * Y - L * C δ) + C (ϖ ^ N) * C δ * L := by
    rw [pow_add, map_mul]
    ring
  rw [e]
  exact dvd_add h (dvd_mul_of_dvd_right hPL _)
end Formalism.ExponentWindows
