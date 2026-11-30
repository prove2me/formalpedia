-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.threshold_final_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:07:55.529141+00:00
-- url     : https://prove2.me/submissions/4fc2b9c7-8381-4edb-9204-c586e9e1c7be

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
import Definitions.hex_8e.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ThresholdFinalFacts
import Theorems.hex_22.hex_54.Thm_Formalism_MainNotions_flipOneThree_Pf_card_first_window
import Theorems.hex_75.hex_06.Thm_Formalism_MainNotions_flipOneThree_Pf_card_second_window
import Theorems.hex_36.hex_d2.Thm_Formalism_MainNotions_flipOneThree_Pf_winFacts_of
import Theorems.hex_cb.hex_4f.Thm_Formalism_MainNotions_flipOneThree_Pf_below_abs
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_02.hex_bf.Thm_Formalism_MainNotions_flipOneThree_Pf_base_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (K : Cst) (hK : K.Pos) : TransportedAlt K (fun _ => ColumnSpanNumericalFacts K) := by
  have h108T : (108 : ℝ) ≤ K.TLP := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨K.TLP, 1, by linarith, one_pos, ?_⟩
  intro CH hCH C _ X h
  have W := winFacts_of K hK CH hCH X h
  have B := base_of K hK CH hCH X h
  have hH := h
  unfold Dat.Hyp HypI at hH
  obtain ⟨_, _, _, _, _, _, _, _, h9, h10, h11, h12, h13, h14, _, h16, _, _, _, _, _, _, h23, h24⟩ := hH
  have hN : (X.TT.card : ℝ) = X.N := rfl
  have hk : (X.m : ℝ) + 1 = X.k := rfl
  rw [hN, hk] at h24
  have h108 : (108 : ℝ) ≤ CH := le_trans h108T hCH
  have hY := B.hY
  have hk5 := B.hk5
  have hN2 := B.hN2
  have hLa := B.hLa1
  have hk0 : 0 < X.k := by linarith
  have hYb : (108 : ℝ) ≤ X.Yb := by linarith
  have hq : (1 : ℝ) ≤ ((X.p : ℝ) ^ X.G') ^ 4 := one_le_pow₀ B.hQ
  have hc8 : (8 : ℝ) ≤ X.cStar := by
    have : 8 ≤ X.cStar := le_trans (by omega) h23
    exact_mod_cast this
  have hS : (8 : ℝ) ≤ (X.cStar : ℝ) + X.N * X.ccl + X.n' * X.ccl := by
    have : (0 : ℝ) ≤ X.N * X.ccl + X.n' * X.ccl := by positivity
    linarith
  have hSN : (X.N : ℝ) * X.ccl ≤ (X.cStar : ℝ) + X.N * X.ccl + X.n' * X.ccl := by
    have : (0 : ℝ) ≤ X.cStar + X.n' * X.ccl := by positivity
    linarith
  set S := (X.cStar : ℝ) + X.N * X.ccl + X.n' * X.ccl with hSdef
  set q := ((X.p : ℝ) ^ X.G') ^ 4 with hqdef
  have hN1 : (1 : ℝ) ≤ X.N := by linarith
  have hcc : (X.ccl : ℝ) ≤ q * S := by
    have hc0 : (0 : ℝ) ≤ X.ccl := by positivity
    have e1 : (X.ccl : ℝ) ≤ X.N * X.ccl := le_mul_of_one_le_left hc0 hN1
    have e2 : S ≤ q * S := le_mul_of_one_le_left (by linarith) hq
    linarith
  have hR : 0 ≤ CH * X.k ^ 3 * X.N * X.Y := by
    have : 0 ≤ CH := by linarith
    positivity
  have hC : CH * X.k ^ 3 * (X.N * X.ccl * X.Y) ≤ X.b' := by
    calc CH * X.k ^ 3 * (X.N * X.ccl * X.Y) = CH * X.k ^ 3 * X.N * X.Y * X.ccl := by ring
      _ ≤ CH * X.k ^ 3 * X.N * X.Y * (q * S) := mul_le_mul_of_nonneg_left hcc hR
      _ = CH * X.k ^ 3 * X.N * q * S * X.Y := by ring
      _ ≤ X.b' := h24
  have hk2 : (25 : ℝ) ≤ X.k ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) hk5 2
    norm_num at this
    linarith
  have hCk2 : (2700 : ℝ) ≤ CH * X.k ^ 2 := by
    have := mul_le_mul h108 hk2 (by norm_num) (by linarith)
    linarith
  have hbk : X.k ≤ X.b' := by
    have f1 : (1 : ℝ) ≤ CH * X.k ^ 2 := by linarith
    have f2 : (1 : ℝ) ≤ CH * X.k ^ 2 * X.N := one_le_mul_of_one_le_of_one_le f1 hN1
    have f3 : (1 : ℝ) ≤ CH * X.k ^ 2 * X.N * q := one_le_mul_of_one_le_of_one_le f2 hq
    have f4 : (1 : ℝ) ≤ CH * X.k ^ 2 * X.N * q * S := one_le_mul_of_one_le_of_one_le f3 (by linarith)
    have f5 : (1 : ℝ) ≤ CH * X.k ^ 2 * X.N * q * S * X.Y := one_le_mul_of_one_le_of_one_le f4 hY
    have f6 := mul_le_mul_of_nonneg_left f5 hk0.le
    linarith
  have hu : (0 : ℝ) ≤ X.N * X.ccl * X.Y := by positivity
  have h2k : 2 * X.k ≤ CH * X.k ^ 3 := by
    have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ CH * X.k ^ 2 by linarith) hk0.le
    linarith
  have h2uk := mul_le_mul_of_nonneg_right h2k hu
  have hQ1 : (108 : ℝ) * 2 ≤ X.Yb * X.N := mul_le_mul hYb hN2 (by norm_num) (by linarith)
  have hQ2 : (216 : ℝ) ≤ X.Yb * X.N * LaI K.C₀ X.N₁ X.ar := by
    have := mul_le_mul hQ1 hLa (by norm_num) (by linarith)
    linarith
  have hb8 := B.hb8
  have hQb : (216 : ℝ) * X.b' ≤ X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * X.b' :=
    mul_le_mul_of_nonneg_right hQ2 (by linarith)
  have h2u : 2 * (X.N * X.ccl * X.Y) ≤ CH * X.k ^ 3 * (X.N * X.ccl * X.Y) :=
    mul_le_mul_of_nonneg_right (by linarith) hu
  have hwa := W.wa_ge
  have hwb := W.wb_ge
  have hwbD : X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * X.b' / X.k - 1 ≥ 2 * X.Y * X.N * X.ccl := by
    rw [ge_iff_le, le_sub_iff_add_le, le_div_iff₀ hk0]
    linarith
  have haN : 2 * X.Y * X.N * X.ccl ≤ ((X.Wa 0).card : ℝ) := by linarith
  have hbN : 2 * X.Y * X.N * X.ccl ≤ ((X.Wb 0).card : ℝ) := by linarith
  have hwa0 : 0 < (X.Wa 0).card := by
    have : (0 : ℝ) < (X.Wa 0).card := by linarith
    exact_mod_cast this
  have hwb0 : 0 < (X.Wb 0).card := by
    have : (0 : ℝ) < (X.Wb 0).card := by
      have : (1 : ℝ) ≤ X.b' / X.k := (one_le_div hk0).2 hbk
      have e : X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * X.b' / X.k = X.Yb * X.N * LaI K.C₀ X.N₁ X.ar * (X.b' / X.k) := by
        ring
      have := mul_le_mul hQ2 this (by norm_num) (by linarith)
      linarith
    exact_mod_cast this
  have ea : (Finset.Icc (X.a + X.ccl) X.ua).card = (X.Wa 0).card - X.ccl := by
    rw [Nat.card_Icc, card_first_window, Nat.sub_sub]
  have eb : (Finset.Icc (X.lb + X.ccl) X.ub).card = (X.Wb 0).card - X.ccl := by
    rw [Nat.card_Icc, card_second_window, Nat.sub_sub]
  refine ⟨W.arnn, W.uann, by linarith [W.blge], W.bunn, hY, by exact_mod_cast B.hN1,
    by exact_mod_cast (show (1 : ℝ) ≤ X.N by linarith), ⟨hwa0, hwb0⟩, ?_, ?_⟩
  · rw [ea, eb]
    exact below_abs X.N _ _ X.ccl X.Y hY haN hbN hwa0 hwb0
  · have hb0 : 0 < X.b' := by linarith
    have hY0 : 0 < X.Y := by linarith
    rw [div_le_div_iff₀ hb0 hY0]
    have h12k : 12 * X.k ≤ CH * X.k ^ 3 := by
      have := mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ CH * X.k ^ 2 by linarith) hk0.le
      linarith
    have := mul_le_mul_of_nonneg_right h12k hu
    linarith
end Formalism.MainNotions.flipOneThree.Pf
