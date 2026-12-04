-- Prove2me | solution 1 for GroundTheory.Global.norm_artinTerm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:08:41.651955+00:00
-- url     : https://prove2.me/submissions/05d66fcc-c972-4a49-bb39-1bfb8f3c8542

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_0a.hex_7f.Thm_GroundTheory_Global_norm_localAverage_le
import Theorems.hex_fb.hex_37.Thm_GroundTheory_Global_artinTerm_zero
import Theorems.hex_95.hex_1c.Thm_GroundTheory_Global_norm_absNorm_cpow_neg_le
import Theorems.hex_98.hex_e2.Thm_GroundTheory_Global_absNorm_rpow_neg_le_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (f : Gal(L/K) → ℂ) {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C) {s : ℂ} {σ : ℝ}
    (hσ : 1 ≤ σ) (hσs : σ ≤ s.re) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    ‖artinTerm K L f s v m‖ ≤ 2 * C * (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) * (1 / 2) ^ m := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  set t : ℝ := (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ht1 : t ≤ 1 / 2 := absNorm_rpow_neg_le_half v hσ
  rcases Nat.eq_zero_or_eq_succ_pred m with rfl | hm
  · rw [artinTerm_zero, norm_zero]
    positivity
  · set k := m.pred
    rw [hm]
    have hy := norm_absNorm_cpow_neg_le v hσs
    rw [← ht] at hy
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    calc ‖artinTerm K L f s v (k + 1)‖
        = ‖localAverage L v f (k + 1)‖ * ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ^ (k + 1) /
            ((k + 1 : ℕ) : ℝ) := by
          rw [artinTerm, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      _ ≤ C * t ^ (k + 1) / 1 := by
          gcongr
          exact norm_localAverage_le v f hC _
      _ = C * (t ^ k * t) := by rw [div_one, pow_succ]
      _ ≤ C * ((1 / 2) ^ k * t) := by gcongr
      _ = 2 * C * t * (1 / 2) ^ (k + 1) := by ring
end GroundTheory.Global
