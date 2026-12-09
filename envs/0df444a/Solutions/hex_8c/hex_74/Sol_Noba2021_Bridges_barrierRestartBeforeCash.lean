-- Prove2me | solution 1 for Noba2021.Bridges.barrierRestartBeforeCash
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:29:21.647513+00:00
-- url     : https://prove2.me/submissions/15d35bb3-646b-4721-be3e-81eae2a3f1a9

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_98.hex_75.Thm_Noba2021_Bridges_stieltjesTranslation
import Theorems.hex_ca.hex_36.Thm_Noba2021_Bridges_stieltjesZeroBeforeAnchor
import Theorems.hex_db.hex_84.Thm_Noba2021_Bridges_largerBandCanonicalMatch
import Mathlib
open MeasureTheory Set Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal
set_option autoImplicit false

theorem solution (Y : ℝ → ℝ) (s a : ℝ) (L R : StieltjesFunction ℝ)
    (hL0 : ∀ t < s, L t = 0) (hR0 : ∀ t < s, R t = 0)
    (hB : ∀ t, Y t-L t+R t ∈ Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t < a} = 0)
    (hR : R.measure {t | 0 < Y t-L t+R t} = 0)
    (hm : Measurable Y)
    (W : ℝ → ℝ) (hW : ∀ t, W t = if t < 0 then 0 else Y (s+t)) (hPath : PathHyp W a) :
    ∀ t, L (s+t) = Lst W a t ∧ R (s+t) = Rst W a t := by
  obtain ⟨B,hB',hBm⟩ := Noba2021.Bridges.stieltjesTranslation L s
  obtain ⟨C,hC',hCm⟩ := Noba2021.Bridges.stieltjesTranslation R s
  have hB0 (t : ℝ) (ht : t < 0) : B t = 0 := (hB' t).trans (hL0 _ (by linarith))
  have hC0 (t : ℝ) (ht : t < 0) : C t = 0 := (hC' t).trans (hR0 _ (by linarith))
  have he (t : ℝ) (ht : 0 ≤ t) : W t-B t+C t = Y (s+t)-L (s+t)+R (s+t) := by
    rw [hW t,if_neg ht.not_gt,hB',hC']
  have hb (t : ℝ) : W t-B t+C t ∈ Icc 0 a := by
    by_cases h : t < 0
    · rw [hW,if_pos h,hB0 t h,hC0 t h,sub_zero,add_zero]
      exact ⟨le_rfl,hPath.pos.le⟩
    · rw [he t (le_of_not_gt h)]
      exact hB _
  have hWm : Measurable W := by
    rw [show W = (fun t : ℝ => if t < 0 then 0 else Y (s+t)) from funext hW]
    exact Measurable.ite measurableSet_Iio measurable_const (hm.comp (measurable_const.add measurable_id))
  have hU : Measurable (fun t => W t-B t+C t) :=
    (hWm.sub B.mono.measurable).add C.mono.measurable
  have hTB := Noba2021.Bridges.stieltjesZeroBeforeAnchor L s hL0
  have hTC := Noba2021.Bridges.stieltjesZeroBeforeAnchor R s hR0
  have hBl : B.measure {t | W t-B t+C t < a} = 0 := by
    rw [hBm,Measure.map_apply (f := fun t : ℝ => t-s) (measurable_id.sub_const s) (measurableSet_lt hU measurable_const)]
    refine measure_mono_null (t := Iio s ∪ {t | Y t-L t+R t < a}) ?_ (measure_union_null hTB hL)
    intro x hx
    by_cases h : x < s
    · exact Or.inl h
    · refine Or.inr ?_
      change W (x-s)-B (x-s)+C (x-s) < a at hx
      rw [he _ (sub_nonneg.mpr (le_of_not_gt h)),show s+(x-s)=x by ring] at hx
      exact hx
  have hCl : C.measure {t | 0 < W t-B t+C t} = 0 := by
    rw [hCm,Measure.map_apply (f := fun t : ℝ => t-s) (measurable_id.sub_const s) (measurableSet_lt measurable_const hU)]
    refine measure_mono_null (t := Iio s ∪ {t | 0 < Y t-L t+R t}) ?_ (measure_union_null hTC hR)
    intro x hx
    by_cases h : x < s
    · exact Or.inl h
    · refine Or.inr ?_
      change 0 < W (x-s)-B (x-s)+C (x-s) at hx
      rw [he _ (sub_nonneg.mpr (le_of_not_gt h)),show s+(x-s)=x by ring] at hx
      exact hx
  obtain ⟨hl,hr⟩ := Noba2021.Bridges.largerBandCanonicalMatch W a hPath B C hB0 hC0 hb hBl hCl
  exact fun t => ⟨(hB' t).symm.trans (congrFun hl t),(hC' t).symm.trans (congrFun hr t)⟩
