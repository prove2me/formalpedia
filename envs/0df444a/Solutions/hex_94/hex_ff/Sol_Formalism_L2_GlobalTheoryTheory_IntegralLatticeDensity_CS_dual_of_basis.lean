-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS.dual_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:45:03.058313+00:00
-- url     : https://prove2.me/submissions/4c039bb6-0dcf-47dc-b046-a991bc5862ab

import Mathlib
import Definitions.hex_84.hex_5d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfTrace
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_f2.hex_48.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CanonicalTranslateJets
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Theorems.hex_55.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CS_cramer

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits Polynomial
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS
theorem _root_.solution (Λ : AddSubgroup ℂ) {w1 w2 : ℂ} (h1 : w1 ∈ Λ) (h2 : w2 ∈ Λ)
    (hD : (starRingEnd ℂ w1 * w2).im ≠ 0) (harea : area Λ = |(starRingEnd ℂ w1 * w2).im|)
    (x : ℂ) (hx : ∀ w ∈ Λ, ∃ b : ℤ, (x * starRingEnd ℂ w / (area Λ : ℂ)).im = b) : x ∈ Λ := by
  obtain ⟨b1, hb1⟩ := hx w1 h1
  obtain ⟨b2, hb2⟩ := hx w2 h2
  rw [Complex.div_ofReal_im, harea] at hb1 hb2
  set D := (starRingEnd ℂ w1 * w2).im with hDdef
  have hA : |D| ≠ 0 := abs_ne_zero.mpr hD
  have e1 : (x * starRingEnd ℂ w1).im = b1 * |D| := (div_eq_iff hA).mp hb1
  have e2 : (x * starRingEnd ℂ w2).im = b2 * |D| := (div_eq_iff hA).mp hb2
  have hc := cramer x w1 w2
  rw [← hDdef, e1, e2] at hc
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have m1 : (b1 : ℂ) * w2 ∈ Λ := by rw [← zsmul_eq_mul]; exact Λ.zsmul_mem h2 b1
  have m2 : (b2 : ℂ) * w1 ∈ Λ := by rw [← zsmul_eq_mul]; exact Λ.zsmul_mem h1 b2
  rcases abs_cases D with ⟨hDa, -⟩ | ⟨hDa, -⟩
  · have : x = (b1 : ℂ) * w2 - (b2 : ℂ) * w1 := by
      apply mul_right_cancel₀ hD'
      rw [hc, hDa]; push_cast; ring
    rw [this]; exact Λ.sub_mem m1 m2
  · have : x = -((b1 : ℂ) * w2 - (b2 : ℂ) * w1) := by
      apply mul_right_cancel₀ hD'
      rw [hc, hDa]; push_cast; ring
    rw [this]; exact Λ.neg_mem (Λ.sub_mem m1 m2)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.CS
