-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Parseval.geom_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:14:17.539967+00:00
-- url     : https://prove2.me/submissions/fc23b586-2136-40cb-ae7b-8b6bc33d91c1

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
import Definitions.hex_23.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualFWeightLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Parseval
namespace GlobalTheory.CompanionTheory.Parseval
theorem _root_.solution (p q r s ζ N D : ℝ) (hD : D = p * s - q * r) (hD0 : D ≠ 0) (hN : 0 ≤ N)
    (h0 : |(s * ζ - r) / D| ≤ N) (h1 : |(p - q * ζ) / D| ≤ N) :
    ((1 + N) ^ 2)⁻¹ ≤ 4 * ((1 + |ζ - (p * q + r * s) / (q ^ 2 + s ^ 2)| /
      (|D| / Real.sqrt (q ^ 2 + s ^ 2))) ^ 2)⁻¹ := by
  have hm : 0 < q ^ 2 + s ^ 2 := by
    rcases eq_or_ne q 0 with hq | hq
    · rcases eq_or_ne s 0 with hs | hs
      · exact absurd (by rw [hD, hq, hs]; ring) hD0
      · positivity
    · positivity
  obtain ⟨m, hmdef⟩ : ∃ m, m = q ^ 2 + s ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hldef⟩ : ∃ l, l = (p * q + r * s) / (q ^ 2 + s ^ 2) := ⟨_, rfl⟩
  rw [← hldef, ← hmdef]
  rw [← hmdef] at hm
  obtain ⟨t, htdef⟩ : ∃ t, t = |ζ - l| / (|D| / Real.sqrt m) := ⟨_, rfl⟩
  rw [← htdef]
  have ht0 : 0 ≤ t := by rw [htdef]; positivity
  have hD2 : 0 < D ^ 2 := by positivity
  have ht2 : t ^ 2 = (ζ - l) ^ 2 * m / D ^ 2 := by
    rw [htdef, div_pow, div_pow, sq_abs, sq_abs, Real.sq_sqrt hm.le]
    field_simp
  have hid : (s * ζ - r) ^ 2 + (p - q * ζ) ^ 2 = m * (ζ - l) ^ 2 + D ^ 2 / m := by
    rw [hldef, ← hmdef]
    have hm' : m ≠ 0 := hm.ne'
    field_simp
    rw [hD, hmdef]
    ring
  have hx : ((s * ζ - r) / D) ^ 2 ≤ N ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hN])
  have hy : ((p - q * ζ) / D) ^ 2 ≤ N ^ 2 := sq_le_sq.2 (by rwa [abs_of_nonneg hN])
  have hsum : ((s * ζ - r) / D) ^ 2 + ((p - q * ζ) / D) ^ 2 = t ^ 2 + 1 / m := by
    rw [div_pow, div_pow, ← add_div, hid, ht2]
    field_simp
  have hinv : 0 < 1 / m := by positivity
  have ht4 : t ^ 2 ≤ 2 * N ^ 2 := by linarith
  have ht : t ≤ 2 * N := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hle : (1 + t) ^ 2 ≤ 4 * (1 + N) ^ 2 := by nlinarith
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
end GlobalTheory.CompanionTheory.Parseval
