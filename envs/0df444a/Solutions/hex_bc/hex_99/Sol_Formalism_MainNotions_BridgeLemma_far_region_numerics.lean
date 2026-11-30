-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.far_region_numerics
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:43.964491+00:00
-- url     : https://prove2.me/submissions/adc9eec2-86d9-4406-b2ac-ef31460a7315

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_b7.hex_b4.Thm_Formalism_MainNotions_BridgeLemma_two_mul_le_height_parameter
import Theorems.hex_ea.hex_f6.Thm_Formalism_MainNotions_BridgeLemma_epsilon_small_bounds
import Theorems.hex_74.hex_99.Thm_Formalism_MainNotions_BridgeLemma_far_region_inequalities
import Theorems.hex_40.hex_61.Thm_Formalism_MainNotions_BridgeLemma_sqrt_two_mul_le_two_sq
import Theorems.hex_17.hex_61.Thm_Formalism_MainNotions_BridgeLemma_pow_neg_pos_and_mul_le_one
import Theorems.hex_55.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_sixty_four_sq_le_of_threshold
import Theorems.hex_1b.hex_f6.Thm_Formalism_HermitianLatticeCounting_Final_S7_farNegligible
import Theorems.hex_92.hex_bc.Thm_Formalism_HermitianLatticeCounting_Final_S7_farPrefactor
import Theorems.hex_36.hex_14.Thm_Formalism_HermitianLatticeCounting_Final_S7_threshFar
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (cε C₁ c₁ A : ℝ) (hcε : 0 < cε) (hcε2 : cε ≤ 1 / 2) (hC₁ : 1 ≤ C₁) (hc₁ : 0 < c₁) (hA : 1 ≤ A) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n q f np : ℕ) (rd g b h : ℝ), 1 ≤ n → 1 ≤ q → q ^ 2 ≤ n → 1 ≤ f → np ≤ f →
      Real.log f ≤ Real.sqrt n → 2 ≤ b → 1 ≤ rd → 1 ≤ g → g ≤ b ^ A →
      C₀ * (n : ℝ) ^ 19 * (f : ℝ) ^ 5 * Real.log (b * rd) ≤ h →
      0 < epsN cε n f ∧ epsN cε n f * Real.sqrt (2 * (q : ℝ)) ≤ 1 ∧ 2 * (n : ℝ) ^ 2 * epsN cε n f ≤ 1 ∧
        32 * (2 * (n : ℝ) ^ 2) ≤ h * epsN cε n f ∧ 16 ≤ h * epsN cε n f ^ 2 ∧
        (3 * Real.sqrt n / (Ydat n f rd g b ^ (-(C₁ * q))) ^ 2) ^ (2 * n ^ 2 * f) * 4 ^ np * (2 * np) *
            Real.exp (-(h * epsN cε n f ^ 2 / 16)) ≤
          Real.exp (-(c₁ * n * f * Real.log n)) := by
  obtain ⟨C', hC', hneg⟩ := Formalism.HermitianLatticeCounting.Final.S7.farNegligible 3 C₁ c₁ 5 (by norm_num) hC₁ hc₁
  obtain ⟨C₀, hC₀, hthr⟩ := Formalism.HermitianLatticeCounting.Final.S7.threshFar (max C' 128) cε A (lt_of_lt_of_le hC' (le_max_left _ _)) hcε hA
  refine ⟨C₀, hC₀, fun n q f np rd g b h hn hq hq2 hf hnp hlf hb hrd hg hgb hh => ?_⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx := hthr n q f rd g b h hn hf hq2 hlf hb hrd hg hgb hh
  obtain ⟨hεpos, hε2n⟩ := epsilon_small_bounds hcε hcε2 hn hf
  have hYn := two_mul_le_height_parameter (rd := rd) (g := g) (b := b) hn hf hrd hg hb
  have hlogY : 1 / 2 ≤ Real.log (Ydat n f rd g b) := by
    have h1 : Real.log 2 ≤ Real.log (Ydat n f rd g b) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    linarith
  have hbig := sixty_four_sq_le_of_threshold hn hq hf (le_max_right C' 128) hlogY hx
  obtain ⟨h32, h16⟩ := far_region_inequalities hεpos hε2n (one_le_pow₀ hnR) hbig
  refine ⟨hεpos, ?_, hε2n, h32, h16, ?_⟩
  · calc epsN cε n f * Real.sqrt (2 * (q : ℝ)) ≤ epsN cε n f * (2 * (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (sqrt_two_mul_le_two_sq hn hq2) hεpos.le
      _ = 2 * (n : ℝ) ^ 2 * epsN cε n f := by ring
      _ ≤ 1 := hε2n
  · obtain ⟨hτpos, hnτ⟩ := pow_neg_pos_and_mul_le_one hq hC₁ hn hYn
    have hpre := Formalism.HermitianLatticeCounting.Final.S7.farPrefactor n f _ hn hf hτpos hnτ
    have hx' : C' * (n : ℝ) ^ 2 * q * f * Real.log (Ydat n f rd g b) ≤ h * epsN cε n f ^ 2 := by
      refine le_trans ?_ hx
      have hl : 0 ≤ Real.log (Ydat n f rd g b) := by linarith
      gcongr
      exact le_max_left _ _
    have hfin := hneg n q f rd g b (h * epsN cε n f ^ 2) hn hq hf hrd hg hb hx'
    have hnpR : (np : ℝ) ≤ f := by exact_mod_cast hnp
    have h4 : (4 : ℝ) ^ np ≤ 4 ^ f := pow_le_pow_right₀ (by norm_num) hnp
    refine le_trans ?_ hfin
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hA0 : 0 ≤ (3 * Real.sqrt n / (Ydat n f rd g b ^ (-(C₁ * q))) ^ 2) ^ (2 * n ^ 2 * f) := by positivity
    calc (3 * Real.sqrt n / (Ydat n f rd g b ^ (-(C₁ * q))) ^ 2) ^ (2 * n ^ 2 * f) * 4 ^ np * (2 * np)
        ≤ (3 * Real.sqrt n / (Ydat n f rd g b ^ (-(C₁ * q))) ^ 2) ^ (2 * n ^ 2 * f) * 4 ^ f * (2 * f) := by
          gcongr
      _ ≤ (3 / Ydat n f rd g b ^ (-(C₁ * q))) ^ (5 * n ^ 2 * f) * (2 * f) :=
          mul_le_mul_of_nonneg_right hpre (by positivity)
end Formalism.MainNotions.BridgeLemma
