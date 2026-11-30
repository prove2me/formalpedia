-- Prove2me | solution 1 for Formalism.ExponentWindows.coe_sum_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T19:48:42.077117+00:00
-- url     : https://prove2.me/submissions/e95966d1-8a72-4819-b0e1-1858da0dbe7e

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent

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
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows
theorem _root_.solution {d : ℕ} (a : Fin d → O) :
    ((∑ i : Fin d, Polynomial.C (a i) * Polynomial.X ^ (i : ℕ) : Polynomial O) :
      PowerSeries O) = ∑ i : Fin d, C (a i) * X ^ (i : ℕ) := by
  have h := map_sum (Polynomial.coeToPowerSeries.ringHom (R := O))
    (fun i : Fin d => Polynomial.C (a i) * Polynomial.X ^ (i : ℕ)) Finset.univ
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_pow, Polynomial.coe_X] at h
  exact h
end Formalism.ExponentWindows
