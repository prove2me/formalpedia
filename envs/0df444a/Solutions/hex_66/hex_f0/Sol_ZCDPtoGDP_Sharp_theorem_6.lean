-- Prove2me | solution 1 for ZCDPtoGDP.Sharp.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:24:14.69314+00:00
-- url     : https://prove2.me/submissions/4530b95f-8d27-4b95-acee-8e7b2e3cc4b4

import Mathlib
import Definitions.hex_e6.hex_2f.Def_ZCDPtoGDP_Sharp_Privacy
import Definitions.hex_96.hex_ec.Def_ZCDPtoGDP_Sharp_Analysis
import Theorems.hex_1a.hex_d7.Thm_ZCDPtoGDP_Sharp_Aux_conversion
import Theorems.hex_9a.hex_53.Thm_ZCDPtoGDP_Sharp_proposition_5

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

namespace ZG_Main

lemma tanh_half_eq (t : ℝ) : Real.tanh (t / 2) = 2 * Real.sigmoid t - 1 := by
  rw [Real.tanh_eq, Real.sigmoid_def]
  have h1 : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have he : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (t / 2) := Real.exp_pos _
  have hq : 0 < Real.exp (-(t / 2)) := Real.exp_pos _
  rw [h2]
  field_simp
  nlinarith [he]

lemma f_strictMonoOn : StrictMonoOn (fun t : ℝ => t * Real.tanh (t / 2)) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  simp only [tanh_half_eq]
  have h1 : Real.sigmoid a < Real.sigmoid b := Real.sigmoid_strictMono hab
  have h2 : (1:ℝ) / 2 ≤ Real.sigmoid a := by
    have := Real.sigmoid_le (show (0:ℝ) ≤ a from ha); rwa [Real.sigmoid_zero, ← one_div] at this
  nlinarith

lemma f_cont : Continuous (fun t : ℝ => t * Real.tanh (t / 2)) := by
  simp only [tanh_half_eq]
  exact continuous_id.mul ((continuous_const.mul _root_.continuous_sigmoid).sub continuous_const)

lemma f_exists (ρ : ℝ) (hρ : 0 ≤ ρ) : ∃ t : ℝ, 0 ≤ t ∧ t * Real.tanh (t / 2) = ρ := by
  set c := Real.tanh (1 / 2) with hc
  have hc0 : 0 < c := by
    rw [hc, show (1:ℝ)/2 = 1/2 from rfl, tanh_half_eq 1]
    have := Real.sigmoid_lt (show (0:ℝ) < 1 by norm_num)
    rw [Real.sigmoid_zero] at this; linarith
  set R := max 1 (ρ / c) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hfR : ρ ≤ R * Real.tanh (R / 2) := by
    have hmono : c ≤ Real.tanh (R / 2) := by
      rw [hc, show (1:ℝ)/2 = 1/2 from rfl, tanh_half_eq, tanh_half_eq]
      have := Real.sigmoid_le hR1; linarith
    have : ρ / c ≤ R := le_max_right _ _
    have : ρ ≤ R * c := by rwa [div_le_iff₀ hc0] at this
    nlinarith
  have h0 : (0:ℝ) * Real.tanh (0 / 2) ≤ ρ := by simp [hρ]
  have := intermediate_value_Icc (show (0:ℝ) ≤ R by linarith) f_cont.continuousOn
  obtain ⟨t, ht, hteq⟩ := this ⟨h0, hfR⟩
  exact ⟨t, ht.1, hteq⟩

end ZG_Main

theorem solution (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∃! t : ℝ, 0 ≤ t ∧ t * Real.tanh (t / 2) = ρ) ∧
    ∀ t : ℝ, 0 ≤ t → t * Real.tanh (t / 2) = ρ →
      (∀ {X : Type u} {Ω : Type v} [MeasurableSpace X] [MeasurableSpace Ω]
          (adj : X → X → Prop), (∀ x x', adj x x' → adj x' x) →
          ∀ (M : Kernel X Ω) [IsMarkovKernel M],
          ZCDPtoGDP.Sharp.IsZCDP adj M ρ →
            ZCDPtoGDP.Sharp.IsGDP adj M (2 * ZCDPtoGDP.Sharp.stdNormalQuantile (Real.sigmoid t))) ∧
      ZCDPtoGDP.Sharp.IsZCDP ZCDPtoGDP.Sharp.rrAdj (ZCDPtoGDP.Sharp.randResp t) ρ ∧
      ∀ μ' : ℝ, μ' < 2 * ZCDPtoGDP.Sharp.stdNormalQuantile (Real.sigmoid t) →
        ¬ ZCDPtoGDP.Sharp.IsGDP ZCDPtoGDP.Sharp.rrAdj (ZCDPtoGDP.Sharp.randResp t) μ' := by
  refine ⟨?_, ?_⟩
  · obtain ⟨t, ht, hteq⟩ := ZG_Main.f_exists ρ hρ
    refine ⟨t, ⟨ht, hteq⟩, ?_⟩
    rintro s ⟨hs, hseq⟩
    exact ZG_Main.f_strictMonoOn.injOn (Set.mem_Ici.2 hs) (Set.mem_Ici.2 ht) (hseq.trans hteq.symm)
  · intro t ht hteq
    have P5 := ZCDPtoGDP.Sharp.proposition_5 t ht
    refine ⟨?_, ?_, ?_⟩
    · intro X Ω _ _ adj hsymm M _ hM
      exact ZCDPtoGDP.Sharp.Aux.conversion ρ t hρ ht hteq adj hsymm M hM
    · rw [← hteq]; exact P5.1
    · exact P5.2.2.2
