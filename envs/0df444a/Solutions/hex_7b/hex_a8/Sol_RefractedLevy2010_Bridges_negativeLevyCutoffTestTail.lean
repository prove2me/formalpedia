-- Prove2me | solution 1 for RefractedLevy2010.Bridges.negativeLevyCutoffTestTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T15:19:37.304228+00:00
-- url     : https://prove2.me/submissions/bf862cb5-0b23-4274-b28d-3646f62b6718

import Mathlib
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν) (T : ℝ≥0) :
    let m := (volume : Measure ℝ).prod ν
    let Cut (n : ℕ) := Ioo (-1:ℝ) 0 ∩ {z : ℝ | ((n:ℝ)+1)⁻¹ ≤ |z|}
    let F (n : ℕ) := (Ioc (0:ℝ) (T:ℝ) ×ˢ Cut n).indicator (fun z : ℝ × ℝ => z.2)
    let Rem (n : ℕ) := ∫⁻ z in Ioo (-1:ℝ) 1 ∩ {z : ℝ | |z| < ((n:ℝ)+1)⁻¹},
        ENNReal.ofReal (z^2) ∂ν
    Tendsto Rem atTop (𝓝 0) ∧
    ∀ n k : ℕ, n ≤ k →
      (eLpNorm (fun z => F k z-F n z) 2 m)^2 ≤ ENNReal.ofReal (T:ℝ)*Rem n := by
  intro m Cut F Rem
  refine ⟨tendsto_lintegral_slice_sq hν,?_⟩
  intro n k hnk
  have hCut : Cut n ⊆ Cut k := by
    intro z hz
    have h := inv_anti₀ (by positivity : 0 < (n:ℝ)+1)
      (add_le_add_left (Nat.cast_le.mpr hnk : (n:ℝ)≤k) 1)
    exact ⟨hz.1,h.trans hz.2⟩
  let A := Ioo (-1:ℝ) 1 ∩ {z : ℝ | |z| < ((n:ℝ)+1)⁻¹}
  let Z := Ioc (0:ℝ) (T:ℝ) ×ˢ A
  have hAm : MeasurableSet A :=
    measurableSet_Ioo.inter (measurableSet_lt continuous_abs.measurable measurable_const)
  have hZ : MeasurableSet Z := measurableSet_Ioc.prod hAm
  have hD (p : ℝ × ℝ) :
      ‖F k p-F n p‖ₑ ^ (2:ℝ) ≤ Z.indicator (fun z : ℝ × ℝ => ENNReal.ofReal (z.2^2)) p := by
    by_cases hp : p ∈ Ioc (0:ℝ) (T:ℝ) ×ˢ Cut k
    · by_cases hpn : p ∈ Ioc (0:ℝ) (T:ℝ) ×ˢ Cut n
      · simp only [F,indicator_of_mem hp,indicator_of_mem hpn,sub_self,enorm_zero,
          ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2),zero_le]
      · have hlt : |p.2| < ((n:ℝ)+1)⁻¹ := by
          by_contra! h
          exact hpn ⟨hp.1,hp.2.1,h⟩
        have hh : p.2 ∈ Ioo (-1:ℝ) 1 := Ioo_subset_Ioo le_rfl (by norm_num) hp.2.1
        have hP : p ∈ Z := ⟨hp.1,hh,hlt⟩
        rw [show F k p=p.2 from indicator_of_mem hp _,show F n p=0 from indicator_of_notMem hpn _,
          sub_zero,indicator_of_mem hP,Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
        rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast,sq_abs]
    · have hn : p ∉ Ioc (0:ℝ) (T:ℝ) ×ˢ Cut n := fun H => hp ⟨H.1,hCut H.2⟩
      simp only [F,indicator_of_notMem hp,indicator_of_notMem hn,sub_self,enorm_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<2),zero_le]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    show ((2:ℝ≥0∞).toReal)=2 by norm_num,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    show (1/2:ℝ)*((2:ℕ):ℝ)=1 by norm_num,ENNReal.rpow_one]
  exact (lintegral_mono hD).trans_eq (by
    rw [lintegral_indicator hZ]
    change (∫⁻ p in Ioc (0:ℝ) (T:ℝ) ×ˢ A,ENNReal.ofReal (p.2^2) ∂(volume.prod ν))=_
    rw [← Measure.prod_restrict,
      lintegral_prod _ (measurable_snd.pow_const 2).ennreal_ofReal.aemeasurable]
    change (∫⁻ _ : ℝ,Rem n ∂volume.restrict (Ioc 0 (T:ℝ)))=_
    rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,sub_zero,mul_comm])
