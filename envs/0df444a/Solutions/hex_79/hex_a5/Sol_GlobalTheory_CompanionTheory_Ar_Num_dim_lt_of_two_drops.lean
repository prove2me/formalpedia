-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.dim_lt_of_two_drops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:10.555117+00:00
-- url     : https://prove2.me/submissions/37482073-3599-4135-9630-65ba3e431419

import Mathlib
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_bc.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_VerticalNumberZeroOfHorizontal
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution {a b : WithBot ℕ∞} {n : ℕ} (h₁ : a + 1 ≤ b)
    (h₂ : b + 1 ≤ ((n + 1 : ℕ) : WithBot ℕ∞)) : a < (n : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact WithBot.bot_lt_coe _
  | coe a =>
    induction b using WithBot.recBotCoe with
    | bot => simp at h₁
    | coe b =>
      have h₁' : a + 1 ≤ b := by exact_mod_cast h₁
      have h₂' : b + 1 ≤ ((n + 1 : ℕ) : ℕ∞) := by exact_mod_cast h₂
      have h₃ : b ≤ (n : ℕ∞) := by
        have : b + 1 ≤ (n : ℕ∞) + 1 := by exact_mod_cast h₂'
        exact (ENat.add_le_add_iff_right ENat.one_ne_top).1 this
      have h₄ : a < (n : ℕ∞) := by
        refine lt_of_lt_of_le ?_ h₃
        refine lt_of_lt_of_le ?_ h₁'
        refine ENat.lt_add_one_iff ?_ |>.2 le_rfl
        rintro rfl
        simp at h₁'
        subst h₁'
        simp at h₃
      exact_mod_cast h₄
end GlobalTheory.CompanionTheory.Ar.Num
