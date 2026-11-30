-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cnd_deepP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:22:40.639206+00:00
-- url     : https://prove2.me/submissions/e5a24f49-caea-4fd5-a212-d1b88edfe6ab

import Definitions.hex_f3.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfKnown
import Definitions.hex_38.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndDiamOfProved
import Theorems.hex_28.hex_a6.Thm_Formalism_MainNotions_LeviCoordinates_cnd_diam_of_proved
import Theorems.hex_24.hex_98.Thm_Formalism_MainNotions_LeviCoordinates_cnd_pointG
import Theorems.hex_58.hex_33.Thm_P2M_Formalism_MainNotions_LeviCoordinates_cnd_Y__ed20b5222dd1
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_LeviCoordinates_CSize_measurableSet_Mod
import Theorems.hex_f2.hex_58.Thm_Formalism_MainNotions_LeviCoordinates_cnd_deep_int
import Theorems.hex_6d.hex_c2.Thm_Formalism_MainNotions_LeviCoordinates_cnd_refine
import Theorems.hex_d7.hex_15.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_anti
import Theorems.hex_6a.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_le_half
import Theorems.hex_98.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_cnd_two_le_Y
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
open Formalism.HermitianLatticeCounting.S7 (P0 b1 Ydat)
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (C Cq : ℝ) (hC : 1 ≤ C) (hCq : 0 ≤ Cq) (hCC : 16 * Cq ≤ C) :
    ∃ C₁₀ : ℝ, 1 ≤ C₁₀ ∧ ∀ C₁ ≥ C₁₀, ∀ (X : CData) (S : CSize X) (volK : ℝ)
    (n₀ : ℕ) (A : ℝ), 1 ≤ n₀ → X.HypB n₀ A → 1 ≤ X.qq → X.FinVol → S.Strata → S.DeepStepsQ volK C Cq →
    ∀ A₁ : ℝ, 1 ≤ A₁ → X.DeepInt A₁ (S.Mod C₁) := by
  obtain ⟨C₀, h1, hpt⟩ := cnd_pointG (4 * C) (by linarith)
  refine ⟨7 * C₀, by linarith, fun C₁ hC₁ X S volK n₀ A hn₀ hX hq hV hst hS A₁ hA₁ => ?_⟩
  obtain ⟨hvK, hvol, hae⟩ := hS
  have hY := cnd_two_le_Y X hn₀ hX
  have hn : 1 ≤ X.I.n := le_trans hn₀ hX.1.1
  have hnR : (1 : ℝ) ≤ (X.I.n : ℝ) := by exact_mod_cast hn
  have hfR : (1 : ℝ) ≤ (X.I.f : ℝ) := by exact_mod_cast one_le_autInst_f X.I
  have hg1 : (1 : ℝ) ≤ (X.g : ℝ) := by exact_mod_cast hX.1.2.2.2.2.2.2.2.1
  have hb : 2 ≤ X.b := hX.1.2.2.1
  have hq2 := (X.qq_spec hX).2
  have hqR : (0 : ℝ) ≤ (X.qq : ℝ) := Nat.cast_nonneg _
  set g' : ℝ := (X.g : ℝ) * (X.I.n : ℝ) ^ 4 * (X.I.f : ℝ) ^ 2 with hg'
  have hg'1 : 1 ≤ g' := by
    have a1 : (1 : ℝ) ≤ (X.I.n : ℝ) ^ 4 := one_le_pow₀ hnR
    have a2 : (1 : ℝ) ≤ (X.I.f : ℝ) ^ 2 := one_le_pow₀ hfR
    have a3 : (1 : ℝ) ≤ (X.g : ℝ) * (X.I.n : ℝ) ^ 4 := by nlinarith
    rw [hg']
    nlinarith
  obtain ⟨hY1, hY7⟩ := cnd_Y' X.I.n X.I.f X.I.rd (X.g : ℝ) X.b hn (one_le_autInst_f X.I) (one_le_discriminant_root X.I) hg1 hb
  have hYY : cn_Y X = Ydat X.I.n X.I.f X.I.rd (X.g : ℝ) X.b := rfl
  rw [← hYY] at hY1 hY7
  have hYpos : 0 < cn_Y X := by linarith
  have hY'pos : 0 < Ydat X.I.n X.I.f X.I.rd g' X.b := lt_of_lt_of_le hYpos hY1
  have hτle : cn_tauS X C₁ ≤ Ydat X.I.n X.I.f X.I.rd g' X.b ^ (-(C₀ * (X.qq : ℝ))) := by
    have hnp : -(C₀ * (X.qq : ℝ)) ≤ 0 := by
      have : 0 ≤ C₀ * (X.qq : ℝ) := mul_nonneg (by linarith) hqR
      linarith
    have e1 : (cn_Y X ^ 7) ^ (-(C₀ * (X.qq : ℝ))) ≤ Ydat X.I.n X.I.f X.I.rd g' X.b ^ (-(C₀ * (X.qq : ℝ))) :=
      Real.rpow_le_rpow_of_nonpos hY'pos hY7 hnp
    have e2 : (cn_Y X ^ 7) ^ (-(C₀ * (X.qq : ℝ))) = cn_Y X ^ (-(7 * C₀ * (X.qq : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hYpos.le]
      congr 1
      push_cast
      ring
    have e3 : cn_tauS X C₁ ≤ cn_Y X ^ (-(7 * C₀ * (X.qq : ℝ))) := cnd_tauS_anti X hC₁ hY
    rw [e2] at e1
    exact le_trans e3 e1
  have hvol4 : X.I.vol X.μf X.fund / volK ≤
      Ydat X.I.n X.I.f X.I.rd g' X.b ^ (4 * C * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ)) := by
    have hex : 0 ≤ C * (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ) := by positivity
    refine le_trans hvol (le_trans (Real.rpow_le_rpow hYpos.le hY1 hex) ?_)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  refine cnd_deep_int X hV (S.measurableSet_Mod hst C₁) ?_ hA₁
  filter_upwards [hae] with x hx hxM
  have hlt : S.tau1 x < cn_tauS X C₁ := not_le.1 hxM
  have hhalf := lt_of_lt_of_le hlt (cnd_tauS_le_half X (by linarith : (1 : ℝ) ≤ C₁) hq hY)
  obtain ⟨a, τ, ha, haq, hpos, htop, hτ1, H⟩ := hx hhalf
  have hrd0 : 0 ≤ X.I.rd := le_trans zero_le_one (one_le_discriminant_root X.I)
  obtain ⟨ρ, Bs, r0, r1, r2, r3⟩ := cnd_refine C hC X.I.n X.qq X.I.f hq (one_le_autInst_f X.I) X.I.rd g' X.b (S.tau1 x)
    X.Dc volK |(X.kerD x).re| (one_le_discriminant_root X.I) hg'1 (hst.2.2.2.2.2.1 x).1 hhalf (Nat.cast_nonneg _) hvK a τ ha haq hpos
    htop hτ1 (fun b' hb1 hb2 => by
      obtain ⟨ρ, s, mult, s0, s1, s2, s3, s4, s5, s6⟩ := H b' hb1 hb2
      refine ⟨ρ, s, mult, s0, ?_, s2, s3, s4, s5, s6⟩
      have hρ₀ : 0 < τ b' / τ (b' + 1) := div_pos (hpos _) (hpos _)
      refine le_trans (cnd_diam_of_proved X Cq ρ _ hCq hρ₀ s1) ?_
      have : 0 ≤ (X.I.n : ℝ) ^ 2 * (X.I.f : ℝ) * g' * X.I.rd * (τ b' / τ (b' + 1)) := by positivity
      nlinarith)
  exact hpt X.I.n X.qq X.I.f X.I.rd g' X.b (S.tau1 x) (cn_tauS X C₁) ρ _ Bs X.Dc _ volK hn hq hq2 (one_le_autInst_f X.I)
    (one_le_discriminant_root X.I) hg'1 hb (hst.2.2.2.2.2.1 x).1 hlt hτle (Nat.cast_nonneg _) hvK ENNReal.toReal_nonneg r0 r1 r2 r3 hvol4
end Formalism.MainNotions.LeviCoordinates
