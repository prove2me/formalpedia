-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_deepV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:23.374221+00:00
-- url     : https://prove2.me/submissions/2eae87d6-1369-4850-a5ee-dbe57c462b6b

import Definitions.hex_f1.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CNDefs
import Definitions.hex_4f.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndTauSLeHalf
import Theorems.hex_98.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_cnd_two_le_Y
import Theorems.hex_bd.hex_16.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_pos
import Theorems.hex_6a.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_le_half
import Theorems.hex_d7.hex_15.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_anti
import Theorems.hex_f2.hex_58.Thm_Formalism_MainNotions_LeviCoordinates_cnd_deep_int
import Theorems.hex_2a.hex_a6.Thm_Formalism_HermitianLatticeCounting_Final_CuspThresholdCounts_deepChainV
import Theorems.hex_50.hex_1b.Thm_Formalism_HermitianLatticeCounting_Final_S7_deepBound
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_CSize_measurableSet_Mod
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (Cd : ℝ) (hCd : 1 ≤ Cd) : ∃ C₁₀ : ℝ, 1 ≤ C₁₀ ∧ ∀ C₁ ≥ C₁₀, ∀ (X : CData) (S : CSize X) (T : CDeep X)
    (n₀ : ℕ) (A : ℝ), 1 ≤ n₀ → X.HypB n₀ A → 1 ≤ X.qq → X.FinVol → S.Strata → S.DeepStepsV T Cd →
    ∀ A₁ : ℝ, 1 ≤ A₁ → X.DeepInt A₁ (S.Mod C₁) := by
  obtain ⟨C', hC', hch⟩ := Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.deepChainV Cd hCd
  obtain ⟨C₁₀, h1, hB⟩ := Formalism.HermitianLatticeCounting.Final.S7.deepBound C' hC'
  refine ⟨C₁₀, h1, fun C₁ hC₁ X S T n₀ A hn₀ hX hq hV hst hS A₁ hA₁ => ?_⟩
  obtain ⟨hvK, hvol, hae⟩ := hS
  have hY := cnd_two_le_Y X hn₀ hX
  have hn : 1 ≤ X.I.n := le_trans hn₀ hX.1.1
  have hg1 : (1 : ℝ) ≤ (X.g : ℝ) := by exact_mod_cast hX.1.2.2.2.2.2.2.2.1
  have hb : 2 ≤ X.b := hX.1.2.2.1
  have hq2 := (X.qq_spec hX).2
  have hD : 0 ≤ X.Dc := Nat.cast_nonneg _
  have hτs := cnd_tauS_pos X C₁ hY
  refine cnd_deep_int X hV (S.measurableSet_Mod hst C₁) ?_ hA₁
  filter_upwards [hae] with x hx hxM
  have hlt : S.tau1 x < cn_tauS X C₁ := not_le.1 hxM
  obtain ⟨a, b, c, d⟩ := hx (lt_of_lt_of_le hlt (cnd_tauS_le_half X (le_trans h1 hC₁) hq hY))
  have h2 := hch X.I.n X.qq X.I.f X.I.rd (X.g : ℝ) X.b (S.tau1 x) (cn_tauS X C₁) (T.rho x)
    |(X.kerD x).re| (T.Bs x) X.Dc (X.I.vol X.μf X.fund) T.volK hn hq hq2 (one_le_autInst_f X.I) (one_le_discriminant_root X.I) hg1 hb
    (hst.2.2.2.2.2.1 x).1 hlt hD hvK ENNReal.toReal_nonneg a b c d hvol
  have h3 := hB X.I.n X.qq X.I.f X.I.rd (X.g : ℝ) X.b hn hq hq2 (one_le_autInst_f X.I) (one_le_discriminant_root X.I) hg1 hb
  have h4 : cn_tauS X C₁ ^ (12 * X.I.n ^ 2 * X.I.f) ≤
      (Formalism.HermitianLatticeCounting.S7.Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b ^ (-(C₁₀ * (X.qq : ℝ)))) ^ (12 * X.I.n ^ 2 * X.I.f) :=
    pow_le_pow_left₀ hτs.le (cnd_tauS_anti X hC₁ hY) _
  have hb1 : 0 ≤ Formalism.HermitianLatticeCounting.S7.b1 X.I.n X.qq X.I.f X.b := by
    unfold Formalism.HermitianLatticeCounting.S7.b1
    positivity
  have hrd0 : 0 ≤ X.I.rd := le_trans zero_le_one (one_le_discriminant_root X.I)
  have hYp : 0 ≤ Formalism.HermitianLatticeCounting.S7.Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b ^ (C' * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) *
      (C' * (X.I.n : ℝ) ^ 4 * (X.I.f : ℝ) ^ 2 * (X.g : ℝ) * X.I.rd * Formalism.HermitianLatticeCounting.S7.b1 X.I.n X.qq X.I.f X.b) ^
        (16 * X.qq * X.I.n ^ 2 * X.I.f) := by
    have h0 : 0 ≤ Formalism.HermitianLatticeCounting.S7.Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b := by
      have : 2 ≤ Formalism.HermitianLatticeCounting.S7.Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b := hY
      linarith
    have hC0 : 0 ≤ C' := by linarith
    exact mul_nonneg (Real.rpow_nonneg h0 _) (pow_nonneg (by positivity) _)
  calc _ ≤ _ := h2
    _ = X.Dc * (Formalism.HermitianLatticeCounting.S7.Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b ^ (C' * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) *
          (C' * (X.I.n : ℝ) ^ 4 * (X.I.f : ℝ) ^ 2 * (X.g : ℝ) * X.I.rd * Formalism.HermitianLatticeCounting.S7.b1 X.I.n X.qq X.I.f X.b) ^
            (16 * X.qq * X.I.n ^ 2 * X.I.f) * cn_tauS X C₁ ^ (12 * X.I.n ^ 2 * X.I.f)) := by ring
    _ ≤ X.Dc * Real.exp (-((X.I.n : ℝ) ^ 2 * (X.I.f : ℝ))) :=
        mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left h4 hYp) h3) hD
end Formalism.MainNotions.LeviCoordinates
