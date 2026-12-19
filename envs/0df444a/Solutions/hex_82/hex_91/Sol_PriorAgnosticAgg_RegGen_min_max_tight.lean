-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_min_max_tight
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T09:35:17.929516+00:00
-- url     : https://prove2.me/submissions/56adb713-7ce9-4905-b926-268b7f2185aa

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_24.hex_86.Thm_PriorAgnosticAgg_RegGen_parity_ge
import Theorems.hex_c4.hex_1e.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate_const
import Theorems.hex_09.hex_77.Thm_PriorAgnosticAgg_minTight_S0
import Theorems.hex_55.hex_89.Thm_PriorAgnosticAgg_minTight_S1

universe u

namespace PriorAgnosticAgg
namespace MinTightMain

/-- cubic Lagrange multiplier for the minimum (tight version) -/
noncomputable def tphi (x : ℝ) : ℝ :=
  (612061/500000:ℝ) + (-2039929/500000:ℝ) * x + (177413/40000:ℝ) * x ^ 2 + (-987823/500000:ℝ) * x ^ 3

lemma tphi_meas : Measurable tphi := by
  unfold tphi; fun_prop

lemma tphi_abs {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |tphi x| ≤ 12 := by
  obtain ⟨h0, h1⟩ := hx
  have a2 : 0 ≤ x ^ 2 := by positivity
  have b2 : x ^ 2 ≤ 1 := by nlinarith
  have a3 : 0 ≤ x ^ 3 := by positivity
  have b3 : x ^ 3 ≤ 1 := by nlinarith
  unfold tphi; rw [abs_le]; constructor <;> linarith

lemma min_pt {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    min a b ^ 2 ≤ 301/1000 - tphi a * a - tphi b * b ∧
    (1 - min a b) ^ 2 ≤ 301/1000 + tphi a * (1 - a) + tphi b * (1 - b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]
    have h0 := minTight_S0 a b ha.1 h hb.2
    have h1 := minTight_S1 a b ha.1 h hb.2
    unfold tphi
    constructor <;> linarith
  · rw [min_eq_right h]
    have h0 := minTight_S0 b a hb.1 h ha.2
    have h1 := minTight_S1 b a hb.1 h ha.2
    unfold tphi
    constructor <;> linarith

lemma max_eq (a b : ℝ) : max a b = 1 - min (1 - a) (1 - b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]; ring
  · rw [max_eq_left h, min_eq_left (by linarith)]; ring

lemma max_pt {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    max a b ^ 2 ≤ 301/1000 - (-tphi (1 - a)) * a - (-tphi (1 - b)) * b ∧
    (1 - max a b) ^ 2 ≤ 301/1000 + (-tphi (1 - a)) * (1 - a) + (-tphi (1 - b)) * (1 - b) := by
  have ha' : 1 - a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - b ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  obtain ⟨h0, h1⟩ := min_pt ha' hb'
  rw [max_eq]
  constructor
  · have e : (1 - (1 - a)) = a := by ring
    have e' : (1 - (1 - b)) = b := by ring
    rw [e, e'] at h1
    linarith
  · have e : 1 - (1 - min (1 - a) (1 - b)) = min (1 - a) (1 - b) := by ring
    rw [e]
    linarith

end MinTightMain

/-- **Minimum and maximum on general structures, to within `3·10⁻⁵`.** -/
theorem RegGen_min_max_tight_aux :
    (((30097 / 100000 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ≤ ((301 / 1000 : ℝ) : EReal)) ∧
    (((30097 / 100000 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ≤ ((301 / 1000 : ℝ) : EReal)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => min x₁ x₂) (43/100) (123/500) (39/500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1
    refine le_trans ?_ h
    rw [EReal.coe_le_coe_iff]
    norm_num [min_def]
  · refine RegGen_multiplier_certificate_const _ MinTightMain.tphi 12 (301 / 1000) ?_ ?_
      MinTightMain.tphi_meas (fun x hx => MinTightMain.tphi_abs hx)
      (fun a ha b hb => MinTightMain.min_pt ha hb)
    · intro a ha b hb
      exact ⟨le_min ha.1 hb.1, (min_le_left _ _).trans ha.2⟩
    · exact measurable_fst.min measurable_snd
  · have h := (RegGen_parity_ge.{u} (fun x₁ x₂ => max x₁ x₂) (43/100) (123/500) (39/500)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.2
    refine le_trans ?_ h
    rw [EReal.coe_le_coe_iff]
    norm_num [max_def]
  · refine RegGen_multiplier_certificate_const _ (fun x => -MinTightMain.tphi (1 - x)) 12 (301 / 1000)
      ?_ ?_ ?_ ?_ (fun a ha b hb => MinTightMain.max_pt ha hb)
    · intro a ha b hb
      exact ⟨ha.1.trans (le_max_left _ _), max_le ha.2 hb.2⟩
    · exact measurable_fst.max measurable_snd
    · exact (MinTightMain.tphi_meas.comp (measurable_const.sub measurable_id)).neg
    · intro x hx
      rw [abs_neg]
      exact MinTightMain.tphi_abs ⟨by linarith [hx.2], by linarith [hx.1]⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (((30097 / 100000 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => min x₁ x₂) ≤ ((301 / 1000 : ℝ) : EReal)) ∧
    (((30097 / 100000 : ℝ) : EReal) ≤ RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ∧
      RegGen.{u} (fun x₁ x₂ => max x₁ x₂) ≤ ((301 / 1000 : ℝ) : EReal)) :=
  RegGen_min_max_tight_aux.{u}
