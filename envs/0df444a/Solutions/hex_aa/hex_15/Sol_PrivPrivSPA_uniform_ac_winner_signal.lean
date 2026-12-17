-- Prove2me | solution 1 for PrivPrivSPA.uniform_ac_winner_signal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:42:41.255195+00:00
-- url     : https://prove2.me/submissions/061c7e52-42b0-40c6-b33b-cd19a31d06ba

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped ENNReal
theorem solution {N : ℕ} (a b : ℝ) (hab : a < b) (i : Fin N) :
    uniformIoo a b ≪ (phiWin a b i).map (Function.eval i) := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  apply Measure.AbsolutelyContinuous.mk
  intro T hT hzero
  have hS : MeasurableSet (sbar a b i) := by
    unfold sbar
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
      (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
  have hfin : volume (sbar a b i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := volume (Set.univ.pi (fun _ : Fin N => Set.Ioo a b))) _ (measure_mono (fun s (h : s ∈ sbar a b i) j _ => h.1 j))
    simp [Real.volume_Ioo,volume_pi_pi]
  rw [Measure.map_apply (measurable_pi_apply i) hT,phiWin,Measure.smul_apply,Measure.restrict_apply (measurable_pi_apply i hT)] at hzero
  have hz : volume (Function.eval i ⁻¹' T ∩ sbar a b i) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (ENNReal.inv_ne_zero.mpr hfin)
  have piece (q : ℚ) (hq : a < (q:ℝ)) : volume (T ∩ Set.Ioo (q:ℝ) b) = 0 := by
    let B (j : Fin N) := if j = i then T ∩ Set.Ioo (q:ℝ) b else Set.Ioo a (q:ℝ)
    have hsub : Set.univ.pi B ⊆ Function.eval i ⁻¹' T ∩ sbar a b i := by
      intro s hs
      have hi : s i ∈ T ∩ Set.Ioo (q:ℝ) b := by simpa [B] using hs i (Set.mem_univ _)
      have hj (j) (h : j ≠ i) : s j ∈ Set.Ioo a (q:ℝ) := by simpa [B,h] using hs j (Set.mem_univ _)
      refine ⟨hi.1,fun j => ?_,le_antisymm (le_ciSup (Finite.bddAbove_range s) i) (ciSup_le fun j => ?_)⟩
      · by_cases h : j=i
        · subst j; exact ⟨hq.trans hi.2.1,hi.2.2⟩
        · exact ⟨(hj j h).1,(hj j h).2.trans (hi.2.1.trans hi.2.2)⟩
      · by_cases h : j=i
        · simp [h]
        · exact ((hj j h).2.trans hi.2.1).le
    have h := measure_mono_null hsub hz
    rw [volume_pi_pi,Finset.prod_eq_zero_iff] at h
    obtain ⟨j,_,hj⟩ := h
    by_cases he : j=i
    · simpa [B,he] using hj
    · simp [B,he,Real.volume_Ioo,ENNReal.ofReal_eq_zero,not_le.mpr (sub_pos.mpr hq)] at hj
  rw [uniformIoo,Measure.smul_apply,Measure.restrict_apply hT]
  suffices volume (T ∩ Set.Ioo a b) = 0 by simp [this]
  apply measure_mono_null (t := ⋃ q : {q : ℚ // a < (q:ℝ)}, T ∩ Set.Ioo ((q:ℚ):ℝ) b)
  · intro t ht
    obtain ⟨q,hq,hqt⟩ := exists_rat_btwn ht.2.1
    exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,ht.1,hqt,ht.2.2⟩
  · exact measure_iUnion_null fun q => piece q q.2
