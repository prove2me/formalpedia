-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.QuadField.norm_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:24:35.803828+00:00
-- url     : https://prove2.me/submissions/ea982439-2d81-4950-81b1-769c9c9e1203

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_1b.hex_1a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorIntegerRingAlmostAllPlaces
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Definitions.hex_f5.hex_36.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareMulOfNonsquareUnits
import Definitions.hex_82.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuadraticBasisIntegralUnramified
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.QuadField
variable {K : Type} [Field K] (w : Valuation K (WithZero (Multiplicative ℤ)))
variable {D : K}
namespace GlobalTheory.CompanionTheory.SW.QuadField
theorem _root_.solution (hD : w D = 1) (hsq : ∀ e : K, w e ≤ 1 → ¬ w (e ^ 2 - D) < 1) {p q : K}
    (hp : w p ≤ 1) (hq : w q ≤ 1) (h : w p = 1 ∨ w q = 1) : w (p ^ 2 - D * q ^ 2) = 1 := by
  rcases lt_or_eq_of_le hq with hq1 | hq1
  · have hp1 : w p = 1 := h.resolve_right (ne_of_lt hq1)
    have hA : w (p ^ 2) = 1 := by rw [map_pow, hp1, one_pow]
    have hB : w (D * q ^ 2) < 1 := by
      rw [map_mul, map_pow, hD, one_mul]
      exact pow_lt_one₀ zero_le' hq1 two_ne_zero
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left w (by rwa [Valuation.map_neg, hA]), hA]
  · have hq0 : q ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hq1
      exact zero_ne_one hq1
    have hsplit : p ^ 2 - D * q ^ 2 = q ^ 2 * ((p / q) ^ 2 - D) := by
      field_simp
    have he : w (p / q) ≤ 1 := by rw [map_div₀, hq1, div_one]; exact hp
    have hle : w ((p / q) ^ 2 - D) ≤ 1 := by
      refine le_trans (Valuation.map_sub w _ _) (max_le ?_ (le_of_eq hD))
      rw [map_pow]
      exact pow_le_one₀ zero_le' he
    have hge : ¬ w ((p / q) ^ 2 - D) < 1 := hsq _ he
    rw [hsplit, map_mul, map_pow, hq1, one_pow, one_mul]
    exact le_antisymm hle (not_lt.1 hge)
end GlobalTheory.CompanionTheory.SW.QuadField
