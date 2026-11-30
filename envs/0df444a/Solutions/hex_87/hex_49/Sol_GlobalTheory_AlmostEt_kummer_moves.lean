-- Prove2me | solution 1 for GlobalTheory.AlmostEt.kummer_moves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:10.672641+00:00
-- url     : https://prove2.me/submissions/21d37a2e-3f63-4f47-9e6c-4d5ca0cc82ab

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_9f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorApproxCriticalRadiusStatement
import Definitions.hex_f0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPthPowerScaleThinShellStatement
import Definitions.hex_30.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubOnePowEqPrimeStatement
import Definitions.hex_2b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerAutomorphismMovesIntegersAlmostUnit
import Theorems.hex_4c.hex_a4.Thm_GlobalTheory_T_exists_pth_power_scale_thin_shell
import Theorems.hex_3e.hex_d7.Thm_GlobalTheory_T_kummer_generator_approx_critical_radius
import Theorems.hex_52.hex_c5.Thm_GlobalTheory_T_valuation_primitiveRoot_sub_one_pow_pred_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
namespace GlobalTheory.AlmostEt
theorem _root_.solution : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (p : ℕ), p.Prime →
    ∀ F : Subfield L, ApproxRoot p v F → 0 < v (p : L) → v (p : L) < 1 →
    ∀ (G : Type) [Group G] [MulSemiringAction G L] (σ : G), (∀ x ∈ F, σ • x = x) →
    ∀ ζ α : L, IsPrimitiveRoot ζ p → α ≠ 0 → α ^ p ∈ F → σ • α = ζ * α → Moves v ⊤ σ := by
  intro L _ v p hp F hF hp0 hp1 G _ _ σ hσ ζ α hζ hα hαp hσα r hr
  obtain ⟨t, hrt, ht1⟩ := exists_between hr
  have ht0 : 0 < t := lt_of_le_of_lt (zero_le') hrt
  set s : ℝ≥0 := t⁻¹ with hs_def
  have hs1 : 1 < s := by rw [hs_def]; exact one_lt_inv₀ ht0 |>.mpr ht1
  have hs0 : 0 < s := lt_trans zero_lt_one hs1
  have hrs : r * s < 1 := by
    rw [hs_def, ← div_eq_mul_inv]; exact (div_lt_one ht0).mpr hrt
  obtain ⟨y, hyF, hy⟩ := GlobalTheory.T.kummer_generator_approx_critical_radius L v p hp F hF hp1 α hαp hp0 s hs1
  have hz := GlobalTheory.T.valuation_primitiveRoot_sub_one_pow_pred_eq L v p hp ζ hζ
  have hp2 : 2 ≤ p := hp.two_le
  have hpn : p - 1 ≠ 0 := by omega
  set β := α - y with hβ_def
  have hσβ : σ • β - β = (ζ - 1) * α := by
    rw [hβ_def, smul_sub, hσα, hσ y hyF]; ring
  have hζ1 : ζ ≠ 1 := hζ.ne_one hp.one_lt
  have hne : σ • β - β ≠ 0 := by
    rw [hσβ]; exact mul_ne_zero (sub_ne_zero.mpr hζ1) hα
  have hβ0 : β ≠ 0 := by
    intro h; apply hne; rw [h, smul_zero, sub_zero]

  have hvβ : v β ≤ s * v (σ • β - β) := by
    have h1 : v β ^ (p - 1) ≤ (s * v (σ • β - β)) ^ (p - 1) := by
      rw [hσβ, map_mul, mul_pow, mul_pow, hz]
      calc v β ^ (p - 1) ≤ s * v (p : L) * v α ^ (p - 1) := hy
        _ ≤ s ^ (p - 1) * v (p : L) * v α ^ (p - 1) := by
          gcongr
          exact le_self_pow₀ hs1.le hpn
        _ = s ^ (p - 1) * (v (p : L) * v α ^ (p - 1)) := by ring
    exact le_of_pow_le_pow_left₀ hpn (zero_le') h1
  obtain ⟨d, hdF, hd0, hdlo, hdhi⟩ := GlobalTheory.T.exists_pth_power_scale_thin_shell L v p hp F hF hp0 hp1 (r * s) hrs β hβ0
  refine ⟨β * d ^ p, Subfield.mem_top _, hdhi, ?_⟩
  have hσx : σ • (β * d ^ p) - β * d ^ p = d ^ p * (σ • β - β) := by
    rw [smul_mul', smul_pow', hσ d hdF]; ring
  rw [hσx]
  have hvx : v (β * d ^ p) ≤ s * v (d ^ p * (σ • β - β)) := by
    rw [map_mul, map_mul]
    calc v β * v (d ^ p) ≤ s * v (σ • β - β) * v (d ^ p) := by gcongr
      _ = s * (v (d ^ p) * v (σ • β - β)) := by ring
  have : r * s < s * v (d ^ p * (σ • β - β)) := lt_of_lt_of_le hdlo hvx
  rw [mul_comm] at this
  exact lt_of_mul_lt_mul_left this (zero_le')
end GlobalTheory.AlmostEt
