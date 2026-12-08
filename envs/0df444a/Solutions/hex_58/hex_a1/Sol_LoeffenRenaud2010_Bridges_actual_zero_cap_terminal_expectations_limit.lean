-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_zero_cap_terminal_expectations_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:56:14.519484+00:00
-- url     : https://prove2.me/submissions/e5b3014a-d093-4303-be0f-55b48ed44dc3

import Theorems.hex_71.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_zero_cap_ruin_clock_limit
import Theorems.hex_d4.hex_e0.Thm_LoeffenRenaud2010_Bridges_actual_zero_cap_reserve_approximation
import Theorems.hex_ba.hex_a2.Thm_LoeffenRenaud2010_Bridges_right_continuous_stopped_payoff_limit
import Theorems.hex_f5.hex_71.Thm_LoeffenRenaud2010_Bridges_actual_avram_deficit_integrable_envelope
import Theorems.hex_75.hex_bf.Thm_LoeffenRenaud2010_Bridges_actual_avram_right_continuous_terminal_geometry
import Theorems.hex_32.hex_b4.Thm_AvramDividend_Classical_barrierStrategy_admissibleLe_nonnegative_barrier
import Theorems.hex_74.hex_15.Thm_AvramDividend_Classical_barrierStrategy_right_continuous_of_le
import Theorems.hex_17.hex_85.Thm_AvramDividend_Classical_rightLimit_eq_of_monotone_right_continuous
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (hq : 0 < q) (hmean : LoeffenRenaud2010.finiteMean X.ν)
    (S K : ℝ) (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hmon : Antitone b) (hbT : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => ∫ w, LoeffenRenaud2010.discountedTerminal X q 0 S K (barrierStrategy X 0 (b n)) w ∂P)
      atTop (𝓝 (∫ w, LoeffenRenaud2010.discountedTerminal X q 0 S K (barrierStrategy X 0 0) w ∂P)) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let D (a : ℝ) := barrierStrategy X 0 a
  let T (a : ℝ) := ruinTime X 0 (D a)
  let U (a : ℝ) := riskProcess X 0 (D a)
  let F (a : ℝ) := LoeffenRenaud2010.discountedTerminal X q 0 S K (D a)
  have hD (a : ℝ) (ha : 0 ≤ a) : IsAdmissible X 0 (D a) :=
    (AvramDividend.Classical.barrierStrategy_admissibleLe_nonnegative_barrier X 0 a le_rfl ha).1
  have hR (a : ℝ) (ha : 0 ≤ a) (w : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s => D a s w) (Ici t) t :=
    AvramDividend.Classical.barrierStrategy_right_continuous_of_le X 0 a ha w t
  have hEq (a : ℝ) (ha : 0 ≤ a) (w : Ω) : LoeffenRenaud2010.terminalSurplus X 0 (D a) w =
      U a (T a w).toNNReal w := by
    change 0 + X.X (T a w).toNNReal w - rightLimit (D a) (T a w).toNNReal w = _
    rw [AvramDividend.Classical.rightLimit_eq_of_monotone_right_continuous
      (D a) w _ ((hD a ha).1.2.1 w) (hR a ha w _)]
    rfl
  have hτ (a : ℝ) (ha : 0 ≤ a) : Measurable (T a) :=
    AvramDividend.Classical.ruinTime_measurable X 0 (D a) (hD a ha).1
  have hG (a : ℝ) (ha : 0 ≤ a) :=
    LoeffenRenaud2010.Bridges.actual_avram_right_continuous_terminal_geometry X 0 q le_rfl
      (D a) (hD a ha) (hR a ha)
  obtain ⟨E,hE,hEnv⟩ :=
    LoeffenRenaud2010.Bridges.actual_avram_deficit_integrable_envelope X q hq hmean
  have hMeas (a : ℝ) (ha : 0 ≤ a) : Measurable (F a) := by
    have H := (hG a ha).2.1
    let G (w : Ω) := if T a w = ⊤ then 0 else Real.exp (-q*(T a w).toReal)
    have hGm : Measurable G := Measurable.ite (hτ a ha (measurableSet_singleton _)) measurable_const
      (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp (hτ a ha)).const_mul (-q)))
    have hh : F a = fun w => S*G w + K*LoeffenRenaud2010.discountedTerminal X q 0 0 1 (D a) w := by
      funext w
      by_cases hw : ruinTime X 0 (D a) w = ⊤ <;>
        simp [F,G,T,LoeffenRenaud2010.discountedTerminal,hw] <;> ring
    rw [hh]
    exact (hGm.const_mul S).add (H.const_mul K)
  have hDom : ∀ᵐ w ∂P, ∀ n, ‖F (b n) w‖ ≤ |S| + |K| * E w := by
    filter_upwards [hEnv] with w hw
    intro n
    have hg := hG (b n) (hb n)
    have hB := (hw.2 0 (D (b n)) hg.1 (hg.2.2.1 w) (hg.2.2.2 w)).2
    by_cases h : T (b n) w = ⊤
    · have hT0 : ruinTime X 0 (D (b n)) w = ⊤ := h
      simp [F,T,LoeffenRenaud2010.discountedTerminal,hT0,
        add_nonneg (abs_nonneg S) (mul_nonneg (abs_nonneg K) hw.1)]
    · let c := Real.exp (-q*(T (b n) w).toReal)
      have hc : 0 ≤ c := Real.exp_nonneg _
      have hcu : c ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ENNReal.toReal_nonneg)
      have hb' : c * |LoeffenRenaud2010.terminalSurplus X 0 (D (b n)) w| ≤ E w := by
        have hN : ruinTime X 0 (D (b n)) w ≠ ⊤ := h
        simpa [LoeffenRenaud2010.discountedTerminal,T,c,hN,Real.norm_eq_abs,abs_mul,abs_of_nonneg hc] using hB
      have hh := abs_add_le S (K * LoeffenRenaud2010.terminalSurplus X 0 (D (b n)) w)
      change ‖(if T (b n) w = ⊤ then 0 else c*(S+K*LoeffenRenaud2010.terminalSurplus X 0 (D (b n)) w))‖ ≤ _
      rw [if_neg h,Real.norm_eq_abs,abs_mul,abs_of_nonneg hc]
      refine (mul_le_mul_of_nonneg_left hh hc).trans ?_
      rw [mul_add,abs_mul]
      have hS := mul_le_mul_of_nonneg_right hcu (abs_nonneg S)
      have hK := mul_le_mul_of_nonneg_left hb' (abs_nonneg K)
      nlinarith
  apply tendsto_integral_filter_of_dominated_convergence (fun w => |S| + |K| * E w)
    (Eventually.of_forall fun n => (hMeas (b n) (hb n)).aestronglyMeasurable)
    (Eventually.of_forall fun n => hDom.mono fun w h => h n)
    ((integrable_const _).add (hE.const_mul _))
  refine ae_of_all _ ?_
  intro w
  have hTL := LoeffenRenaud2010.Bridges.actual_zero_cap_ruin_clock_limit X w b hb hbT hmon
  have hge (n : ℕ) : T 0 w ≤ T (b n) w := by
    unfold T ruinTime
    refine le_iInf fun t => le_iInf fun ht => ?_
    have hp := lt_of_le_of_lt
      (LoeffenRenaud2010.Bridges.actual_zero_cap_reserve_approximation X (b n) (hb n) w t).1 ht
    exact (iInf_le _ t).trans (iInf_le _ hp)
  have hU (n : ℕ) (t : ℝ≥0) : ‖U (b n) t w - U 0 t w‖ ≤ b n := by
    obtain ⟨hl,hh⟩ := LoeffenRenaud2010.Bridges.actual_zero_cap_reserve_approximation X (b n) (hb n) w t
    change U 0 t w ≤ U (b n) t w at hl
    change U (b n) t w ≤ U 0 t w+b n at hh
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  have hU₀ : ContinuousWithinAt (fun t => U 0 t w) (Ici (T 0 w).toNNReal) (T 0 w).toNNReal :=
    (continuousWithinAt_const.add (X.rightCont w _)).sub (hR 0 le_rfl w _)
  have HF (a : ℝ) (ha : 0 ≤ a) :
      F a w = if T a w = ⊤ then 0 else Real.exp (-q*(T a w).toReal)*(S+K*U a (T a w).toNNReal w) := by
    unfold F LoeffenRenaud2010.discountedTerminal
    rw [hEq a ha w]
  change Tendsto (fun n => F (b n) w) atTop (𝓝 (F 0 w))
  simp_rw [fun n => HF (b n) (hb n),HF 0 le_rfl]
  exact LoeffenRenaud2010.Bridges.right_continuous_stopped_payoff_limit
    (fun n => T (b n) w) (T 0 w) hTL hge (fun n t => U (b n) t w) (fun t => U 0 t w) b hbT hU hU₀ q S K
