-- Prove2me | solution 1 for VerticalOwnership.CheapTalk.eq_E_1_denominator_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T09:11:04.285411+00:00
-- url     : https://prove2.me/submissions/9f4e7144-b2a1-4bd8-a69d-e1ce93c16ccd

import Mathlib
import Definitions.hex_9b.hex_43.Def_VerticalOwnership_CheapTalk_Setting

open MeasureTheory ProbabilityTheory Filter Topology
open VerticalOwnership.CheapTalk

theorem solution (M : Model) (hM : M.Standing) :
    0 < M.πs M.μL 0 M.KL - M.πs M.μL 0 M.KH := by
  have := hM.prob
  have hw : 0 < M.w := by linarith [hM.c_pos, hM.c_lt_w]
  have hzs1 : M.zs < 1 := by
    unfold Model.zs
    have : 0 < M.c / M.w := div_pos hM.c_pos hw
    linarith
  have hzs0 : 0 < M.zs := by
    unfold Model.zs
    rw [sub_pos, div_lt_one hw]; exact hM.c_lt_w
  set a := M.Finv M.zs with ha_def
  have hlow : ∀ x ∈ {x : ℝ | M.zs ≤ cdf M.P x}, M.εlo ≤ x := by
    intro x hx
    by_contra h
    push_neg at h
    have h1 := (cdf M.P).mono h.le
    rw [hM.cdf_εlo] at h1
    simp only [Set.mem_setOf_eq] at hx
    linarith
  have hbdd : BddBelow {x : ℝ | M.zs ≤ cdf M.P x} := ⟨M.εlo, hlow⟩
  have hne : {x : ℝ | M.zs ≤ cdf M.P x}.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_cdf_atTop M.P).eventually (lt_mem_nhds hzs1)).exists
    exact ⟨x, hx.le⟩
  have hlo : M.εlo ≤ a := le_csInf hne hlow
  have hlt : ∀ x < a, cdf M.P x < M.zs := by
    intro x hx
    by_contra h
    push_neg at h
    have := csInf_le hbdd (show x ∈ {x : ℝ | M.zs ≤ cdf M.P x} from h)
    rw [ha_def, Model.Finv] at hx
    linarith
  have hcont : Function.leftLim (cdf M.P) a = cdf M.P a := by
    have h0 : M.P {a} = 0 := hM.density (Real.volume_singleton)
    have h1 := (cdf M.P).measure_singleton a
    rw [measure_cdf, h0] at h1
    have h2 := (cdf M.P).mono.leftLim_le (le_refl a)
    have h3 : cdf M.P a - Function.leftLim (cdf M.P) a ≤ 0 := ENNReal.ofReal_eq_zero.mp h1.symm
    linarith
  have hFa : cdf M.P a ≤ M.zs := by
    rw [← hcont]
    refine le_of_tendsto ((cdf M.P).mono.tendsto_leftLim a) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (hlt x hx).le
  have hFa' : M.zs ≤ cdf M.P a := by
    have hc := ((cdf M.P).right_continuous a).mono Set.Ioi_subset_Ici_self
    refine ge_of_tendsto hc.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : sInf {x : ℝ | M.zs ≤ cdf M.P x} < x := hx
    obtain ⟨y, hyS, hyx⟩ := exists_lt_of_csInf_lt hne hx'
    exact le_trans hyS ((cdf M.P).mono hyx.le)
  have hFeq : cdf M.P a = M.zs := le_antisymm hFa hFa'
  have hKL : M.KL = M.μL + a := rfl
  have hKH : M.KH = M.μH + a := rfl
  have hLH : M.KL < M.KH := by rw [hKL, hKH]; linarith [hM.μL_lt_μH]
  have hKL0 : 0 ≤ M.KL := by rw [hKL]; linarith [hM.demand_nonneg]
  set d := M.KH - M.KL with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  have hPI : (M.P (Set.Ioi a)).toReal = M.c / M.w := by
    rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf, hFeq,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr hzs1.le) ENNReal.one_ne_top,
      ENNReal.toReal_ofReal hzs0.le, ENNReal.toReal_one]
    unfold Model.zs; ring
  have hi : Integrable (fun ε : ℝ => ε) M.P := hM.integrable
  have hf : ∀ K : ℝ, Integrable (fun ε : ℝ => M.w * min K (max (M.μL + ε) 0) - M.c * K) M.P :=
    fun K => (((integrable_const K).inf (((integrable_const M.μL).add hi).sup
      (integrable_const 0))).const_mul M.w).sub (integrable_const _)
  have hind : Integrable (fun ε => (Set.Ioi a).indicator (1 : ℝ → ℝ) ε) M.P :=
    (integrable_const (1:ℝ)).indicator measurableSet_Ioi
  have hu : Integrable (fun ε => M.c * d - M.w * d * (Set.Ioi a).indicator (1 : ℝ → ℝ) ε) M.P :=
    (integrable_const _).sub (hind.const_mul _)
  have hu0 : ∫ ε, (M.c * d - M.w * d * (Set.Ioi a).indicator (1 : ℝ → ℝ) ε) ∂M.P = 0 := by
    rw [integral_sub (integrable_const _) (hind.const_mul _), integral_const, integral_const_mul,
      integral_indicator_one measurableSet_Ioi]
    simp only [smul_eq_mul, measureReal_def, hPI, measure_univ, ENNReal.toReal_one, one_mul]
    field_simp
    ring
  have hG : Integrable (fun ε => M.w * (d * (Set.Ioi a).indicator (1 : ℝ → ℝ) ε -
      (min M.KH (max (M.μL + ε) 0) - min M.KL (max (M.μL + ε) 0)))) M.P := by
    refine (((hf M.KL).sub (hf M.KH)).sub hu).congr (Filter.Eventually.of_forall fun ε => ?_)
    simp only [Pi.sub_apply]
    rw [hd]; ring
  have hIoc : 0 < M.P (Set.Ioc a (a + d / 2)) := by
    rw [← measure_cdf M.P, StieltjesFunction.measure_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr
      (hM.strictMono a (a + d / 2) hlo (by linarith) (by linarith)))
  unfold Model.πs
  rw [← integral_sub (hf _) (hf _)]
  have hsplit : ∫ ε, ((M.w * min M.KL (max (M.μL + ε) 0) - M.c * M.KL) -
      (M.w * min M.KH (max (M.μL + ε) 0) - M.c * M.KH)) ∂M.P =
      ∫ ε, M.w * (d * (Set.Ioi a).indicator (1 : ℝ → ℝ) ε -
        (min M.KH (max (M.μL + ε) 0) - min M.KL (max (M.μL + ε) 0))) ∂M.P +
      ∫ ε, (M.c * d - M.w * d * (Set.Ioi a).indicator (1 : ℝ → ℝ) ε) ∂M.P := by
    rw [← integral_add hG hu]
    congr 1; ext ε; rw [hd]; ring
  rw [hsplit, hu0, add_zero]
  refine (integral_pos_iff_support_of_nonneg (fun ε => ?_) hG).mpr ?_
  · show (0:ℝ) ≤ M.w * (d * (Set.Ioi a).indicator (1 : ℝ → ℝ) ε -
      (min M.KH (max (M.μL + ε) 0) - min M.KL (max (M.μL + ε) 0)))
    apply mul_nonneg hw.le
    by_cases hε : ε ∈ Set.Ioi a
    · rw [Set.indicator_of_mem hε, Pi.one_apply, mul_one]
      rcases le_total (max (M.μL + ε) 0) M.KL with h1 | h1
      · rw [min_eq_right h1, min_eq_right (h1.trans hLH.le)]; linarith
      · rw [min_eq_left h1]
        have := min_le_left M.KH (max (M.μL + ε) 0)
        linarith
    · rw [Set.indicator_of_notMem hε]
      have hε' : ε ≤ a := not_lt.mp hε
      have hm : max (M.μL + ε) 0 ≤ M.KL := max_le (by rw [hKL]; linarith) hKL0
      rw [min_eq_right hm, min_eq_right (hm.trans hLH.le)]
      simp
  · refine lt_of_lt_of_le hIoc (measure_mono fun ε hε => ?_)
    obtain ⟨h1, h2⟩ := hε
    have hD : max (M.μL + ε) 0 = M.μL + ε := max_eq_left (by rw [hKL] at hKL0; linarith)
    simp only [Function.mem_support]
    show M.w * (d * (Set.Ioi a).indicator (1 : ℝ → ℝ) ε -
      (min M.KH (max (M.μL + ε) 0) - min M.KL (max (M.μL + ε) 0))) ≠ 0
    rw [Set.indicator_of_mem (show ε ∈ Set.Ioi a from h1), Pi.one_apply, mul_one, hD,
      min_eq_right (show M.μL + ε ≤ M.KH by rw [hKH]; rw [hd, hKL, hKH] at h2; linarith),
      min_eq_left (show M.KL ≤ M.μL + ε by rw [hKL]; linarith)]
    have : 0 < M.w * (d - (M.μL + ε - M.KL)) := mul_pos hw (by rw [hKL]; linarith)
    exact this.ne'


