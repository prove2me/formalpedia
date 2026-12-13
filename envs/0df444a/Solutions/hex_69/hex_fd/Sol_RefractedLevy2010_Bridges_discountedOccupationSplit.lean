-- Prove2me | solution 1 for RefractedLevy2010.Bridges.discountedOccupationSplit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:49:54.618883+00:00
-- url     : https://prove2.me/submissions/95f6c411-c8d8-48df-8f65-224c91b9a111

import Mathlib

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Classical
noncomputable section

theorem solution (F : ℝ → ℝ) (hF : Measurable F) (B : Set ℝ) (hB : MeasurableSet B)
    (q : ℝ) (T K : ℝ≥0∞) (s : ℝ) (hs : 0 ≤ s)
    (K' : ℝ≥0∞) (hT : T < K → T = ENNReal.ofReal s)
    (hK : T < K → ∀ u > 0, ENNReal.ofReal (s+u) < K ↔ ENNReal.ofReal u < K') :
    (∫⁻ t in Ioi (0 : ℝ), if F t ∈ B ∧ ENNReal.ofReal t < K then
        ENNReal.ofReal (Real.exp (-q*t)) else 0) =
      (∫⁻ t in Ioi (0 : ℝ), if F t ∈ B ∧ ENNReal.ofReal t < min T K then
        ENNReal.ofReal (Real.exp (-q*t)) else 0) +
      if T < K then ENNReal.ofReal (Real.exp (-q*s)) *
        (∫⁻ t in Ioi (0 : ℝ), if F (s+t) ∈ B ∧ ENNReal.ofReal t < K' then
          ENNReal.ofReal (Real.exp (-q*t)) else 0) else 0 := by
  by_cases hTK : T < K
  · let G (t : ℝ) := if F t ∈ B ∧ ENNReal.ofReal t < K then
      ENNReal.ofReal (Real.exp (-q*t)) else 0
    let H (t : ℝ) := if F t ∈ B ∧ ENNReal.ofReal t < min T K then
      ENNReal.ofReal (Real.exp (-q*t)) else 0
    have hT' := hT hTK
    have hS : Ioc (0 : ℝ) s ∪ Ioi s = Ioi 0 := by
      ext t
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · rintro (h | h); exact h.1; exact hs.trans_lt h
      · intro ht
        by_cases hh : t ≤ s
        · exact Or.inl ⟨ht,hh⟩
        · exact Or.inr (lt_of_not_ge hh)
    have hdis : Disjoint (Ioc (0 : ℝ) s) (Ioi s) :=
      disjoint_left.mpr fun _ a b => b.not_ge a.2
    have hfirst : (∫⁻ t in Ioc (0 : ℝ) s,G t) = ∫⁻ t in Ioi (0 : ℝ),H t := by
      have h₁ : (∫⁻ t in Ioc (0 : ℝ) s,G t) = ∫⁻ t in Ioc (0 : ℝ) s,H t := by
        have hNe : ∀ᵐ t ∂(volume.restrict (Ioc (0 : ℝ) s)), t ≠ s := by
          apply ae_iff.mpr
          have he : {t : ℝ | ¬ t ≠ s} = {s} := by ext t; simp
          rw [he,Measure.restrict_apply (measurableSet_singleton s)]
          exact measure_mono_null inter_subset_left (measure_singleton s)
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume),hNe] with t ht hts
        have hh : ENNReal.ofReal t < T := by
          rw [hT']
          exact (ENNReal.ofReal_lt_ofReal_iff (ht.1.trans_le ht.2)).2 (lt_of_le_of_ne ht.2 hts)
        simp only [G,H,min_eq_left hTK.le,if_pos hh,and_true]
        by_cases h : F t ∈ B
        · simp [h,hh,hh.trans hTK]
        · simp [h]
      have h₂ : (∫⁻ t in Ioi s,H t) = 0 := by
        rw [← lintegral_zero]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
        have hn : ¬ ENNReal.ofReal t < T := by rw [hT']; exact not_lt_of_ge (ENNReal.ofReal_le_ofReal ht.le)
        simp [H,min_eq_left hTK.le,hn]
      rw [← hS,lintegral_union measurableSet_Ioi hdis,h₂,add_zero,h₁]
    have hsecond : (∫⁻ t in Ioi s,G t) = ENNReal.ofReal (Real.exp (-q*s)) *
        ∫⁻ t in Ioi (0 : ℝ), if F (s+t) ∈ B ∧ ENNReal.ofReal t < K' then
          ENNReal.ofReal (Real.exp (-q*t)) else 0 := by
      let D (t : ℝ) := if F (s+t) ∈ B ∧ ENNReal.ofReal t < K' then
          ENNReal.ofReal (Real.exp (-q*t)) else 0
      have hD : Measurable D := (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-q*t)))).ite
        ((hB.preimage (hF.comp (measurable_const.add measurable_id))).inter
          (measurableSet_lt ENNReal.measurable_ofReal measurable_const)) measurable_const
      have hm : MeasurePreserving (fun t : ℝ => s+t) volume volume := measurePreserving_add_left volume s
      have hm' : MeasurableEmbedding (fun t : ℝ => s+t) := (Homeomorph.addLeft s).measurableEmbedding
      have hpre : (fun t : ℝ => s+t) ⁻¹' Ioi s = Ioi 0 := by ext t; simp
      have ht := hm.setLIntegral_comp_preimage_emb hm' G (Ioi s)
      rw [hpre] at ht
      rw [← ht,← lintegral_const_mul _ hD]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
      have hh := hK hTK t ht
      simp only [G,Set.mem_Ioi] at hh ⊢
      change (if F (s+t) ∈ B ∧ ENNReal.ofReal (s+t) < K then _ else _) = _
      by_cases h : F (s+t) ∈ B ∧ ENNReal.ofReal t < K'
      · have hE : Real.exp (-q*(s+t)) = Real.exp (-q*s)*Real.exp (-q*t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [if_pos ⟨h.1,hh.mpr h.2⟩, show D t = _ from if_pos h,hE,ENNReal.ofReal_mul (Real.exp_pos _).le]
      · rw [if_neg (fun H => h ⟨H.1,hh.mp H.2⟩), show D t = _ from if_neg h,mul_zero]
    change (∫⁻ t in Ioi (0 : ℝ),G t) = (∫⁻ t in Ioi (0 : ℝ),H t) + _
    rw [if_pos hTK,← hS,lintegral_union measurableSet_Ioi hdis,hfirst,hsecond,hS]
  · rw [min_eq_right (le_of_not_gt hTK),if_neg hTK,add_zero]
