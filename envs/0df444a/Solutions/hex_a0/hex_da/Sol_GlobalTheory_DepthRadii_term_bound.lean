-- Prove2me | solution 1 for GlobalTheory.DepthRadii.term_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:21:29.002323+00:00
-- url     : https://prove2.me/submissions/6feed5c8-5a11-4196-9c76-41cc30b03e4e

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_f6.hex_37.Thm_GlobalTheory_DepthRadii_radius_neg_one
import Theorems.hex_37.hex_0d.Thm_GlobalTheory_DepthRadii_radius_anti
import Theorems.hex_16.hex_f9.Thm_GlobalTheory_DepthRadii_radius_le_top
import Theorems.hex_42.hex_16.Thm_GlobalTheory_DepthRadii_radius_ge
import Theorems.hex_19.hex_44.Thm_GlobalTheory_DepthRadii_radius_rec
import Theorems.hex_04.hex_22.Thm_GlobalTheory_DepthRadii_big_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
namespace GlobalTheory.DepthRadii
theorem _root_.solution {C : Type} [Field C] (v : AddValuation C (WithTop ℝ)) {p : ℕ} (hp : 3 ≤ p)
    {d : ℕ} (dp : Fin d → ℤ) (c : Fin d → ℕ → Fin d → C) (hdp : ∀ a, -1 ≤ dp a)
    (hc : ∀ a (n : ℕ) b, ((-(n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b))
    (hgood : ∀ a, 0 ≤ dp a → c a 1 = 0 ∧
        (∀ (n : ℕ) b, 1 ≤ n → ((1 - (n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b)) ∧
        (∀ b, c a 2 b ≠ 0 → dp a - 1 ≤ dp b))
    (a : Fin d) (n : ℕ) (b : Fin d) (hn : 1 ≤ n) (hne : c a n b ≠ 0) :
    ((radius p (dp b) - (p : ℝ) ^ n * radius p (dp a) : ℝ) : WithTop ℝ) ≤ v (c a n b) := by
  have hp' : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hpm : 0 < (p : ℝ) - 1 := by linarith
  have hQ : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  rcases lt_or_ge (dp a) 0 with ha | ha
  ·
    have ha' : dp a = -1 := by have := hdp a; omega
    refine le_trans (WithTop.coe_le_coe.mpr ?_) (hc a n b)
    rw [ha', radius_neg_one hp]
    have hb := radius_le_top hp (hdp b)
    set w := 1 / ((p : ℝ) - 1) with hwdef
    have hw : ((p : ℝ) - 1) * w = 1 := mul_one_div_cancel hpm.ne'
    have hw0 : 0 < w := one_div_pos.mpr hpm
    have hbern : 1 + (n : ℝ) * ((p : ℝ) - 1) ≤ (p : ℝ) ^ n := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ (p : ℝ) - 1 by linarith) n
      simpa using this
    have hprod := mul_nonneg (sub_nonneg.mpr hbern) hw0.le
    have hnw : (n : ℝ) * (((p : ℝ) - 1) * w) = n := by rw [hw, mul_one]
    nlinarith [hprod, hnw, hb]
  · obtain ⟨hc1, hcn, hc2⟩ := hgood a ha
    refine le_trans (WithTop.coe_le_coe.mpr ?_) (hcn n b hn)
    rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with h1 | h2 | h3
    · subst h1
      exact absurd (show c a 1 b = 0 by rw [hc1]; rfl) hne
    ·
      subst h2
      have hb : dp a - 1 ≤ dp b := hc2 b hne
      have := radius_anti hp hb
      rw [← radius_rec hp] at this
      push_cast
      linarith
    ·
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have hb := radius_le_top hp (hdp b)
      have hge := radius_ge hp (dp a)
      have hbig := big_pow hp' m
      set u := 1 / ((p : ℝ) ^ 2 - 1) with hudef
      have hu : ((p : ℝ) ^ 2 - 1) * u = 1 := mul_one_div_cancel hQ.ne'
      have hu0 : 0 < u := one_div_pos.mpr hQ
      have hC : 1 / ((p : ℝ) - 1) = ((p : ℝ) + 1) * u := by
        rw [hudef, mul_one_div, div_eq_div_iff hpm.ne' hQ.ne']
        ring
      have hA := mul_le_mul_of_nonneg_right hbig hu0.le
      have hB := mul_le_mul_of_nonneg_left hge (pow_nonneg (by linarith : (0 : ℝ) ≤ p) (m + 3))
      have hu' : ((m : ℝ) + 2) * (((p : ℝ) ^ 2 - 1) * u) = (m : ℝ) + 2 := by rw [hu, mul_one]
      push_cast
      nlinarith [hA, hB, hb, hC, hu']
end GlobalTheory.DepthRadii
