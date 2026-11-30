-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:24:14.626201+00:00
-- url     : https://prove2.me/submissions/c53e8fa1-5c14-4601-b413-a56a4556b34a

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_15.hex_20.Thm_ZCDPtoGDP_Sharp_eq_11
import Theorems.hex_33.hex_7c.Thm_ZCDPtoGDP_Sharp_eq_13
import Theorems.hex_36.hex_d2.Thm_ZCDPtoGDP_Sharp_lemma_19
import Theorems.hex_d4.hex_b8.Thm_ZCDPtoGDP_Sharp_Aux_g_facts
import Theorems.hex_32.hex_bb.Thm_ZCDPtoGDP_Sharp_Aux_phi_facts
import Theorems.hex_52.hex_47.Thm_ZCDPtoGDP_Sharp_Aux_bern_renyi
import Theorems.hex_05.hex_4f.Thm_ZCDPtoGDP_Sharp_Aux_kzcdp_sym_ge
import Theorems.hex_60.hex_d8.Thm_ZCDPtoGDP_Sharp_Aux_rr_zcdp

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ZG_L20
open ZCDPtoGDP.Sharp

lemma sig_logit (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) : Real.sigmoid (Real.log (p / (1 - p))) = p := by
  have h1 : 0 < 1 - p := by linarith
  rw [Real.sigmoid_def, Real.exp_neg, Real.exp_log (div_pos hp0 h1)]
  field_simp
  ring

/-- `μ⁻¹_zCDP(2 g(a)) = a tanh(a/2)`. -/
lemma muinv_two_g (a : ℝ) (ha : 0 ≤ a) : muZCDPInv (2 * gFun a) = a * Real.tanh (a / 2) := by
  obtain ⟨g0, -, gmono, -, hΦg, -, -, -⟩ := Aux.g_facts
  have hm : 0 ≤ 2 * gFun a := by have := gmono.monotone ha; rw [g0] at this; linarith
  obtain ⟨_, hs, -, hat⟩ := (ZCDPtoGDP.Sharp.eq_11).1 _ hm
  have h2 : 2 * gFun a / 2 = gFun a := by ring
  generalize Real.log (stdNormalCDF (2 * gFun a / 2) / stdNormalCDF (-(2 * gFun a) / 2)) = a' at hs hat
  have hsame : a' = a := Real.sigmoid_injective (by rw [hs, h2, hΦg])
  rw [← hat, hsame]

/-- The core comparison for `c ≥ 0`. -/
lemma core (c d : ℝ) (hc : 0 ≤ c) (hd : 0 < d) :
    ((muZCDPInv (gFun (c + d) - gFun (c - d)) : ℝ) : EReal) ≤
      kZCDP (Real.sigmoid (c - d)) (Real.sigmoid (c + d)) := by
  obtain ⟨g0, -, gmono, -, hΦg, -, gonto, -⟩ := Aux.g_facts
  -- K_zCDP ≥ K(c,d)
  have hK : ((kBound c d : ℝ) : EReal) ≤ kZCDP (Real.sigmoid (c - d)) (Real.sigmoid (c + d)) := by
    rcases lt_or_eq_of_le hc with hcpos | hc0
    · obtain ⟨-, hle, heq⟩ := ZCDPtoGDP.Sharp.eq_13 c d hcpos hd
      rw [← heq]; exact hle
    · subst hc0
      have := Aux.kzcdp_sym_ge d hd.le
      simpa [kBound] using this
  set m := gFun (c + d) - gFun (c - d) with hm
  have hmpos : 0 < m := by have := gmono (show c - d < c + d by linarith); rw [hm]; linarith
  set a := Real.log (stdNormalCDF (m / 2) / (1 - stdNormalCDF (m / 2))) with ha
  have hga : gFun a = m / 2 := gonto (m / 2)
  have hapos : 0 < a := by
    by_contra hneg; push Not at hneg
    have := gmono.monotone hneg; rw [g0, hga] at this; linarith
  have hsep : gFun (c + d) - gFun (c - d) = 2 * gFun a := by rw [hga]; ring
  obtain ⟨h19, h19eq⟩ := ZCDPtoGDP.Sharp.lemma_19 c d a hc hd hapos hsep
  have hμ : muZCDPInv m = a * Real.tanh (a / 2) := by
    rw [show m = 2 * gFun a by rw [hga]; ring]; exact muinv_two_g a hapos.le
  rw [hμ, ← h19eq]
  exact (EReal.coe_le_coe_iff.2 h19).trans hK

lemma kzcdp_reflect (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    kZCDP (1 - q) (1 - p) = kZCDP p q := by
  unfold kZCDP
  congr 1; funext η
  have hη := η.2
  have e1 := (Aux.bern_renyi (1 - q) (1 - p) η.1 (by linarith) (by linarith) (by linarith) (by linarith) hη).2
  have e2 := (Aux.bern_renyi (1 - p) (1 - q) η.1 (by linarith) (by linarith) (by linarith) (by linarith) hη).2
  have e3 := (Aux.bern_renyi p q η.1 hp0 hp1 hq0 hq1 hη).2
  have e4 := (Aux.bern_renyi q p η.1 hq0 hq1 hp0 hp1 hη).2
  rw [e1, e2, e3, e4]
  simp only [sub_sub_cancel]
  rw [add_comm (ENNReal.ofReal (1 - q) ^ η.1 * _), add_comm (ENNReal.ofReal (1 - p) ^ η.1 * _), max_comm]

end ZG_L20

open ZCDPtoGDP.Sharp in
theorem solution :
    (∀ p q : ℝ, 0 < p → p < q → q < 1 →
      ((muZCDPInv (mSep p q) : ℝ) : EReal) ≤ kZCDP p q) ∧
    ∀ a : ℝ, 0 < a →
      mSep (Real.sigmoid (-a)) (Real.sigmoid a) = 2 * stdNormalQuantile (Real.sigmoid a) ∧
      kZCDP (Real.sigmoid (-a)) (Real.sigmoid a) =
        ((muZCDPInv (mSep (Real.sigmoid (-a)) (Real.sigmoid a)) : ℝ) : EReal) := by
  obtain ⟨g0, godd, gmono, -, hΦg, -, gonto, -⟩ := Aux.g_facts
  have part1 : ∀ p q : ℝ, 0 < p → p < q → q < 1 →
      ((muZCDPInv (mSep p q) : ℝ) : EReal) ≤ kZCDP p q := by
    intro p q hp hpq hq
    set u := Real.log (p / (1 - p)) with hu
    set v := Real.log (q / (1 - q)) with hv
    have hσu : Real.sigmoid u = p := ZG_L20.sig_logit p hp (by linarith)
    have hσv : Real.sigmoid v = q := ZG_L20.sig_logit q (by linarith) hq
    have huv : u < v := by rw [← Real.sigmoid_lt_iff, hσu, hσv]; exact hpq
    have hd : 0 < (v - u) / 2 := by linarith
    have hm : mSep p q = gFun v - gFun u := by
      unfold mSep gFun; rw [hσu, hσv]
    rcases le_or_gt 0 ((u + v) / 2) with hc | hc
    · have := ZG_L20.core ((u + v) / 2) ((v - u) / 2) hc hd
      rw [show (u + v) / 2 + (v - u) / 2 = v by ring, show (u + v) / 2 - (v - u) / 2 = u by ring,
        hσu, hσv] at this
      rwa [hm]
    · have := ZG_L20.core (-((u + v) / 2)) ((v - u) / 2) (by linarith) hd
      rw [show -((u + v) / 2) + (v - u) / 2 = -u by ring, show -((u + v) / 2) - (v - u) / 2 = -v by ring,
        Real.sigmoid_neg, Real.sigmoid_neg, hσu, hσv, godd, godd,
        ZG_L20.kzcdp_reflect p q hp.le (by linarith) (by linarith) hq.le] at this
      rw [hm]; convert this using 3; ring
  refine ⟨part1, fun a ha => ?_⟩
  have hms : mSep (Real.sigmoid (-a)) (Real.sigmoid a) = 2 * stdNormalQuantile (Real.sigmoid a) := by
    unfold mSep
    have : stdNormalQuantile (Real.sigmoid (-a)) = - stdNormalQuantile (Real.sigmoid a) := godd a
    rw [this]; ring
  refine ⟨hms, le_antisymm ?_ ?_⟩
  · -- upper bound via randomized response
    have hval : muZCDPInv (mSep (Real.sigmoid (-a)) (Real.sigmoid a)) = a * Real.tanh (a / 2) := by
      rw [hms]; exact ZG_L20.muinv_two_g a ha.le
    rw [hval]
    unfold kZCDP
    refine iSup_le fun η => ?_
    obtain ⟨h1, h2⟩ := Aux.rr_zcdp a η.1 η.2
    have hmax : max (renyiDiv η.1 (bern (Real.sigmoid (-a))) (bern (Real.sigmoid a)))
        (renyiDiv η.1 (bern (Real.sigmoid a)) (bern (Real.sigmoid (-a)))) ≤
        ((a * Real.tanh (a / 2) * η.1 : ℝ) : EReal) := max_le h2 h1
    have hηpos : 0 < η.1 := by linarith [η.2]
    have := mul_le_mul_of_nonneg_left hmax (show (0:EReal) ≤ ((η.1⁻¹ : ℝ) : EReal) from
      EReal.coe_nonneg.2 (inv_nonneg.2 hηpos.le))
    rwa [← EReal.coe_mul, show η.1⁻¹ * (a * Real.tanh (a / 2) * η.1) = a * Real.tanh (a / 2) by
      field_simp] at this
  · exact part1 _ _ (Real.sigmoid_pos _) (Real.sigmoid_lt (by linarith)) (Real.sigmoid_lt_one _)
