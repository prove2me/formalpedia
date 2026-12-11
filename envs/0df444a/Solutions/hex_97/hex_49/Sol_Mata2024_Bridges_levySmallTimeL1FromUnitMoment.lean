-- Prove2me | solution 1 for Mata2024.Bridges.levySmallTimeL1FromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:41:50.419926+00:00
-- url     : https://prove2.me/submissions/08d76068-c310-4e22-832a-dbad3f4dafbc

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_49.hex_a9.Thm_Mata2024_Bridges_levyLevelIntegrableFromUnitMoment
import Theorems.hex_d8.hex_04.Thm_Mata2024_Bridges_levySmallTimeMixedMomentFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, |M.X t ω| ∂P) (𝓝 0) (𝓝 0) := by
  obtain ⟨C,hC,hB⟩ := Mata2024.Bridges.levySmallTimeMixedMomentFromUnitMoment M hM
  let k (x : ℝ) := min (x^2) |x|
  have hnon (x : ℝ) : 0 ≤ k x := le_min (sq_nonneg _) (abs_nonneg _)
  have he (ε : ℝ) (hε : 0 < ε) (x : ℝ) : |x| ≤ ε+(1+ε⁻¹)*k x := by
    rcases le_or_gt |x| ε with h | h
    · exact h.trans (le_add_of_nonneg_right (by positivity [hnon x]))
    · rcases min_choice (x^2) |x| with h' | h'
      · change min (x^2) |x| = x^2 at h'
        unfold k
        rw [h']
        have hh : |x| ≤ (x^2)/ε := by
          apply (le_div_iff₀ hε).mpr
          rw [← sq_abs]
          nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h.le)]
        exact hh.trans (by
          rw [add_mul,one_mul,div_eq_mul_inv,mul_comm ε⁻¹]
          nlinarith [sq_nonneg x])
      · change min (x^2) |x| = |x| at h'
        unfold k
        rw [h',add_mul,one_mul]
        linarith [mul_nonneg (inv_nonneg.mpr hε.le) (abs_nonneg x)]
  have heI (t : ℝ≥0) : Integrable (fun ω => k (M.X t ω)) P := by
    have H := Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM t
    have hk : Continuous k := by unfold k; fun_prop
    refine H.abs.mono' (hk.measurable.comp_aemeasurable H.aemeasurable).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hnon _)]
      exact min_le_right _ _)
  have hbound (ε : ℝ) (hε : 0 < ε) (t : ℝ≥0) (ht : t ≤ 1) :
      (∫ ω, |M.X t ω| ∂P) ≤ ε+(1+ε⁻¹)*((t:ℝ)*C.toReal) := by
    have hK := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hC.ne) (hB t ht)
    change (∫⁻ ω, ENNReal.ofReal (k (M.X t ω)) ∂P).toReal ≤ _ at hK
    rw [← ofReal_integral_eq_lintegral_ofReal (heI t) (Eventually.of_forall (fun _ => hnon _)),
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => hnon _)),ENNReal.toReal_mul,ENNReal.coe_toReal] at hK
    have H := integral_mono (Mata2024.Bridges.levyLevelIntegrableFromUnitMoment M hM t).abs
      ((integrable_const ε).add ((heI t).const_mul (1+ε⁻¹))) (fun ω => he ε hε (M.X t ω))
    change (∫ ω, |M.X t ω| ∂P) ≤ (∫ ω, ε+(1+ε⁻¹)*k (M.X t ω) ∂P) at H
    rw [integral_add (integrable_const ε) ((heI t).const_mul (1+ε⁻¹)),
      integral_const,probReal_univ,one_smul,integral_const_mul] at H
    exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hK (by positivity)))
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    exact Eventually.of_forall (fun _ => hl.trans_le (integral_nonneg (fun _ => abs_nonneg _)))
  · intro u hu
    let ε := u/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlim : Tendsto (fun t : ℝ≥0 => ε+(1+ε⁻¹)*((t:ℝ)*C.toReal)) (𝓝 0) (𝓝 ε) := by
      have hh : Continuous (fun t : ℝ≥0 => ε+(1+ε⁻¹)*((t:ℝ)*C.toReal)) := by fun_prop
      simpa only [NNReal.coe_zero,zero_mul,mul_zero,add_zero] using hh.tendsto 0
    have hlt : ε < u := by dsimp [ε]; linarith
    have h1 : ∀ᶠ t : ℝ≥0 in 𝓝 0, t < 1 := gt_mem_nhds (by norm_num)
    filter_upwards [h1,hlim.eventually (gt_mem_nhds hlt)] with t ht ht'
    exact (hbound ε hε t ht.le).trans_lt ht'
