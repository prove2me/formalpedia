-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.weylDim_cons_le_choose_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:40.486848+00:00
-- url     : https://prove2.me/submissions/866093cb-32d7-4bd3-afb7-884f04bba488

import Definitions.hex_57.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgeFamOf
import Definitions.hex_6a.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_RankMulConductorDivLeOne
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b0.hex_ac.Def_Formalism_PolynomialDimension_MultinomialDepth_FrameMultinomialBoundHolds
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Theorems.hex_0a.hex_bf.Thm_Formalism_CountingSumsFrames_gram_choose_prod
import Theorems.hex_f0.hex_60.Thm_Formalism_CountingSumsFrames_gram_key
import Theorems.hex_0a.hex_a2.Thm_Formalism_CountingSumsFrames_gram_prod_le
import Theorems.hex_9e.hex_e0.Thm_Formalism_CountingSumsFrames_gram_weylDim_cons
import Theorems.hex_36.hex_87.Thm_Formalism_CountingSumsFrames_gram_weylDim_pos
import Theorems.hex_ef.hex_50.Thm_Formalism_CountingSumsFrames_one_sub_mul_mul_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.CountingSumsFrames
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (m : ℕ) (mu : Fin (m + 1) → ℤ) (a' : ℕ) (c₀ : ℕ) (a : ℝ) (ha : 0 < a) (hanti : Antitone mu)
    (hmu : ∀ i, 0 ≤ mu i ∧ mu i ≤ c₀) (haa' : a ≤ a') :
    (1 - ((m : ℝ) + 2) * c₀ / a) * (weylDim (m + 2) (Fin.cons ((a' : ℤ) + mu 0) mu) : ℝ) ≤
      ((a' + m + 1).choose (m + 1) : ℝ) * (weylDim (m + 1) mu : ℝ) := by
  have hcons : weylDim (m + 2) (Fin.cons ((a' : ℤ) + mu 0) mu) =
      (∏ j : Fin (m + 1), (((((a' : ℤ) + mu 0 - mu j : ℤ)) : ℚ) + ((j : ℕ) : ℚ) + 1) / (((j : ℕ) : ℚ) + 1)) *
        weylDim (m + 1) mu := gram_weylDim_cons (m + 1) ((a' : ℤ) + mu 0) mu
  have hP : (((∏ j : Fin (m + 1), (((((a' : ℤ) + mu 0 - mu j : ℤ)) : ℚ) + ((j : ℕ) : ℚ) + 1) /
      (((j : ℕ) : ℚ) + 1)) : ℚ) : ℝ) =
      ∏ j : Fin (m + 1), ((a' : ℝ) + (mu 0 : ℝ) - (mu j : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1) := by
    rw [Rat.cast_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    push_cast
    ring
  rw [hcons, Rat.cast_mul, hP]
  have hW : (0 : ℝ) < (weylDim (m + 1) mu : ℝ) := by exact_mod_cast gram_weylDim_pos (m + 1) mu hanti
  have hc0 : (0 : ℝ) ≤ c₀ := Nat.cast_nonneg c₀
  have hx : (0 : ℝ) ≤ (c₀ : ℝ) / a := div_nonneg hc0 ha.le
  have hxa : (c₀ : ℝ) / a * a = c₀ := div_mul_cancel₀ _ ha.ne'
  have hmu0c : ((mu 0 : ℤ) : ℝ) ≤ c₀ := by exact_mod_cast (hmu 0).2
  have hf : ∀ j : Fin (m + 1),
      0 ≤ ((a' : ℝ) + (mu 0 : ℝ) - (mu j : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1) := by
    intro j
    have h1 : ((mu j : ℤ) : ℝ) ≤ mu 0 := by exact_mod_cast hanti (Fin.zero_le j)
    have h2 : (0 : ℝ) ≤ a' := Nat.cast_nonneg a'
    have h3 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    apply div_nonneg <;> linarith
  have hfg : ∀ j : Fin (m + 1),
      ((a' : ℝ) + (mu 0 : ℝ) - (mu j : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1) ≤
        (1 + (c₀ : ℝ) / a) * (((a' : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1)) := by
    intro j
    have h1 : (0 : ℝ) ≤ mu j := by exact_mod_cast (hmu j).1
    have h3 : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
    have h4 : (c₀ : ℝ) / a * a ≤ (c₀ : ℝ) / a * ((a' : ℝ) + ((j : ℕ) : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hx
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hPle := gram_prod_le (m + 1) _ _ ((c₀ : ℝ) / a) hf hfg
  have hC := gram_choose_prod a' (m + 1)
  rw [show a' + (m + 1) = a' + m + 1 by ring] at hC
  rw [← hC] at hPle
  have hP0 : 0 ≤ ∏ j : Fin (m + 1),
      ((a' : ℝ) + (mu 0 : ℝ) - (mu j : ℝ) + ((j : ℕ) : ℝ) + 1) / (((j : ℕ) : ℝ) + 1) :=
    Finset.prod_nonneg fun j _ => hf j
  have hkey : (1 - ((m : ℝ) + 2) * c₀ / a) * (1 + (c₀ : ℝ) / a) ^ (m + 1) ≤ 1 := by
    apply gram_key (m + 1) _ _ hx
    have e : ((m : ℝ) + 2) * c₀ / a = ((m : ℝ) + 2) * ((c₀ : ℝ) / a) := by ring
    rw [e]
    push_cast
    nlinarith
  exact one_sub_mul_mul_le _ _ _ _ _ (m + 1) hW.le hP0 (Nat.cast_nonneg _) hPle hkey
end Formalism.MainNotions.Pf14
