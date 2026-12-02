-- Prove2me | solution 1 for CNFLearnMQ.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:09:47.033742+00:00
-- url     : https://prove2.me/submissions/3e648242-f28a-4da6-a6d3-dfb6a757359a

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 600000

private noncomputable abbrev H (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2
private noncomputable abbrev G (y : ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ y ≤ H x}

private theorem logtwo_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

private theorem Hmono : StrictMonoOn H (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  exact (div_lt_div_iff_of_pos_right logtwo_pos).2
    (Real.binEntropy_strictMonoOn (by simpa using hx) (by simpa using hy) hxy)

private theorem inverse_props {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    G t ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ H (G t) = t := by
  have h0 : H 0 = 0 := by simp [H]
  have hhalf : H (1 / 2) = 1 := by
    simp only [H, one_div, Real.binEntropy_two_inv, div_self logtwo_pos.ne']
  have hc : Continuous H := Real.binEntropy_continuous.div_const _
  obtain ⟨a, ha, hat⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hc.continuousOn (show t ∈ Set.Icc (H 0) (H (1 / 2)) by
      rw [h0, hhalf]; exact ⟨ht0.le, ht1.le⟩)
  have hGa : G t = a := by
    apply IsLeast.csInf_eq
    refine ⟨⟨ha, hat.ge⟩, ?_⟩
    intro b hb
    by_contra hn
    have hh := Hmono hb.1 ha (lt_of_not_ge hn)
    linarith [hb.2]
  rw [hGa]
  refine ⟨⟨?_, ?_⟩, hat⟩
  · by_contra hn
    have haz : a = 0 := le_antisymm (le_of_not_gt hn) ha.1
    rw [haz, h0] at hat
    linarith
  · by_contra hn
    have hah : a = 1 / 2 := le_antisymm ha.2 (le_of_not_gt hn)
    rw [hah, hhalf] at hat
    linarith

private theorem entropy_chord {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (ha : a ≤ 1) : b / a * H a < H b := by
  have ha0 : 0 < a := hb.trans hba
  have hratio : b / a < 1 := (div_lt_one ha0).2 hba
  have hconc := Real.strictConcave_binEntropy.2
    (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (show a ∈ Set.Icc (0 : ℝ) 1 from ⟨ha0.le, ha⟩)
    (ne_of_lt ha0) (show 0 < 1 - b / a by linarith)
    (div_pos hb ha0) (show 1 - b / a + b / a = 1 by ring)
  have hmul : b / a * a = b := div_mul_cancel₀ b ha0.ne'
  simp only [smul_eq_mul, mul_zero, zero_add, Real.binEntropy_zero, hmul] at hconc
  have hd := (div_lt_div_iff_of_pos_right logtwo_pos).2 hconc
  simpa only [H, mul_div_assoc] using hd

/-- The entropy inverse has strictly decreasing reciprocal perspective on `(1, ∞)`. -/
theorem solution : StrictAntiOn (fun x : ℝ => x * G (1 / x)) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := hx
  have hy1 : 1 < y := hy
  have hx0 : 0 < x := lt_trans (by norm_num) hx1
  have hy0 : 0 < y := lt_trans (by norm_num) hy1
  have hix : 0 < 1 / x ∧ 1 / x < 1 := ⟨one_div_pos.mpr hx0, (div_lt_one hx0).2 hx1⟩
  have hiy : 0 < 1 / y ∧ 1 / y < 1 := ⟨one_div_pos.mpr hy0, (div_lt_one hy0).2 hy1⟩
  obtain ⟨ha, hat⟩ := inverse_props hix.1 hix.2
  obtain ⟨hb, hbt⟩ := inverse_props hiy.1 hiy.2
  have hi : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx0 hxy
  have hba : G (1 / y) < G (1 / x) := by
    by_contra hn
    have hm := Hmono.monotoneOn ⟨ha.1.le, ha.2.le⟩ ⟨hb.1.le, hb.2.le⟩
      (le_of_not_gt hn)
    rw [hat, hbt] at hm
    exact (not_le_of_gt hi) hm
  have hch := entropy_chord hb.1 hba (show G (1 / x) ≤ 1 by linarith [ha.2])
  rw [hat, hbt] at hch
  have hdiv : G (1 / y) < (1 / y) * G (1 / x) * x := by
    have h1 := (div_lt_iff₀ hx0).mp (show (G (1 / y) / G (1 / x)) / x < 1 / y by
      simpa only [mul_one_div] using hch)
    have h2 := (div_lt_iff₀ ha.1).mp h1
    nlinarith
  have hmul := mul_lt_mul_of_pos_left hdiv hy0
  have hcancel : y * ((1 / y) * G (1 / x) * x) = x * G (1 / x) := by
    field_simp
  rw [hcancel] at hmul
  exact hmul

#print axioms solution
