-- Prove2me | solution 1 for Formalism.ExponentWindows.TwoDown.satSpan_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:48:11.0829+00:00
-- url     : https://prove2.me/submissions/5d11a082-c004-458a-a1d5-49a85ec7a853

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown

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
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] (ϖ : O)
variable [IsDomain O]
namespace Formalism.ExponentWindows.TwoDown
theorem _root_.solution {f g : PowerSeries O} (hf : SatSpan ϖ f) (hg : SatSpan ϖ g) :
    SatSpan ϖ (f * g) := by
  by_cases f0 : f = 0
  · rw [f0, zero_mul]; rw [f0] at hf; exact hf
  intro N z hz
  have hzf : z ∈ Ideal.span {f} := hf N z (Ideal.mem_span_singleton.mpr
      (dvd_trans (dvd_mul_right f g) (Ideal.mem_span_singleton.mp hz)))
  obtain ⟨z', rfl⟩ := Ideal.mem_span_singleton'.mp hzf
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hz
  have h1 : C (ϖ ^ N) * z' = w * g := by
    apply mul_right_cancel₀ f0
    linear_combination -hw
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp (hg N z' (by
    rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
  exact Ideal.mem_span_singleton'.mpr ⟨t, by ring⟩
end Formalism.ExponentWindows.TwoDown
