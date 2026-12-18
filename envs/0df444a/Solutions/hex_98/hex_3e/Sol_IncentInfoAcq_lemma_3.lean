-- Prove2me | solution 1 for IncentInfoAcq.lemma_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:40:23.749087+00:00
-- url     : https://prove2.me/submissions/b891d266-c632-47b8-96a2-9e4247917a8f

import Mathlib
import Definitions.hex_e2.hex_73.Def_IncentInfoAcq_GeneralTransfer


open IncentInfoAcq MeasureTheory Set Filter Topology

private lemma density_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {l : ℝ} (hl : 0 < l)
    (s : ℝ) : Integrable (fun x => sigDens ϕ x s l) :=
  ((hϕ.2.2.1.comp_mul_left' hl.ne').comp_sub_right s).const_mul l

private lemma payoff_continuous {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {t : ℝ → ℝ → ℝ}
    (ht : IsGeneralTransfer t) {l : ℝ} (hl : 0 < l) :
    Continuous (fun p : ℝ × ℝ => generalPayoff ϕ t l p.1 p.2) := by
  let G := fun (p : ℝ × ℝ) (y : ℝ) => t (y+p.2) p.2 * sigDens ϕ (y+p.2) p.1 l
  have heq : (fun p : ℝ × ℝ => generalPayoff ϕ t l p.1 p.2) = fun p => ∫ y, G p y := by
    funext p
    exact (integral_add_right_eq_self (fun x => t x p.2 * sigDens ϕ x p.1 l) p.2).symm
  rw [heq]
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have hc := hϕ.1.continuous
  have hn := hϕ.2.1
  let K := |p.2-p.1| + 1
  let B := fun y : ℝ => (Icc (-2*K) (2*K)).indicator (fun _ => l * ϕ 0) y + l * ϕ (l/2*y)
  have hB : Integrable B := by
    have h : IntegrableOn (fun _ : ℝ => l * ϕ 0) (Icc (-2*K) (2*K)) := integrableOn_const (by simp)
    exact (h.integrable_indicator measurableSet_Icc).add
      ((hϕ.2.2.1.comp_mul_left' (show l/2 ≠ 0 by positivity)).const_mul l)
  have hrad {x y : ℝ} (h : |x| ≤ |y|) : ϕ y ≤ ϕ x := by
    have habs (z : ℝ) : ϕ |z| = ϕ z := by
      rcases le_total 0 z with hz|hz
      · rw [abs_of_nonneg hz]
      · rw [abs_of_nonpos hz, hϕ.2.2.2.2.1]
    simpa only [habs] using hϕ.2.2.2.2.2 (abs_nonneg x) (abs_nonneg y) h
  refine tendsto_integral_filter_of_dominated_convergence (F := G) (f := G p) B ?_ ?_ hB ?_
  · exact Eventually.of_forall fun q => ((ht.1.comp (show Measurable (fun y => (y+q.2,q.2)) by fun_prop)).mul
      (show Measurable (fun y => sigDens ϕ (y+q.2) q.1 l) by unfold sigDens; fun_prop)).aestronglyMeasurable
  · have hk : ∀ᶠ q : ℝ × ℝ in 𝓝 p, |q.2-q.1| < K :=
      ((continuous_snd.sub continuous_fst).abs.continuousAt).eventually (gt_mem_nhds (show |p.2-p.1| < K by unfold K; linarith))
    filter_upwards [hk] with q hq
    refine Eventually.of_forall fun y => ?_
    obtain ⟨ht0,ht1⟩ := ht.2.1 (y+q.2) q.2
    have hsg : 0 ≤ sigDens ϕ (y+q.2) q.1 l := mul_nonneg hl.le (hn _)
    unfold G B
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hsg)]
    refine (mul_le_of_le_one_left hsg ht1).trans ?_
    unfold sigDens
    by_cases hy : y ∈ Icc (-2*K) (2*K)
    · rw [indicator_of_mem hy]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hrad (by rw [abs_zero]; exact abs_nonneg _)) hl.le)
        (mul_nonneg hl.le (hn _))
    rw [indicator_of_notMem hy, zero_add]
    apply mul_le_mul_of_nonneg_left _ hl.le
    apply hrad
    rw [abs_mul, abs_mul, abs_of_pos hl, abs_of_pos (half_pos hl), div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hl.le
    have hle : 2*K < |y| := by
      by_contra! h
      exact hy ⟨by linarith [(abs_le.mp h).1], (abs_le.mp h).2⟩
    have htri := abs_sub (y+q.2-q.1) (q.2-q.1)
    rw [show y+q.2-q.1-(q.2-q.1) = y by ring] at htri
    linarith
  · refine Eventually.of_forall fun y => ?_
    have hty : Continuous (fun q : ℝ × ℝ => t (y+q.2) q.2) := (ht.2.2.1.continuous y).comp continuous_snd
    have hG : Continuous (fun q => G q y) := hty.mul (by unfold sigDens; fun_prop)
    exact hG.tendsto p

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (t : ℝ → ℝ → ℝ) (ht : IsGeneralTransfer t)
    (s lam : ℝ) (hlam : 0 < lam) :
    ∃ a : ℝ, ∀ a' : ℝ, generalPayoff ϕ t lam s a' ≤ generalPayoff ϕ t lam s a := by
  have hc : Continuous (generalPayoff ϕ t lam s) :=
    (payoff_continuous hϕ ht hlam).comp (continuous_const.prodMk continuous_id)
  have hn (x : ℝ) : 0 ≤ sigDens ϕ x s lam := mul_nonneg hlam.le (hϕ.2.1 _)
  by_cases h : ∃ a, 0 < generalPayoff ϕ t lam s a
  · obtain ⟨a,ha⟩ := h
    apply hc.exists_forall_ge' a
    have hlim : Tendsto (generalPayoff ϕ t lam s) (cocompact ℝ) (𝓝 0) := by
      have hd : Measurable (fun x => sigDens ϕ x s lam) := by
        have hc' := hϕ.1.continuous
        unfold sigDens
        fun_prop
      have : (cocompact ℝ).IsCountablyGenerated := by
        rw [cocompact_eq_atBot_atTop]
        infer_instance
      rw [← integral_zero ℝ ℝ (μ := volume)]
      refine tendsto_integral_filter_of_dominated_convergence
        (F := fun b x => t x b * sigDens ϕ x s lam) (fun x => sigDens ϕ x s lam) ?_ ?_ (density_integrable hϕ hlam s) ?_
      · exact Eventually.of_forall fun b => ((ht.1.comp (measurable_id.prodMk measurable_const)).mul hd).aestronglyMeasurable
      · exact Eventually.of_forall fun b => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht.2.1 x b).1 (hn x))]
          exact mul_le_of_le_one_left (hn x) (ht.2.1 x b).2
      · refine Eventually.of_forall fun x => ?_
        have hx : Tendsto (t x) (cocompact ℝ) (𝓝 0) := by
          refine Metric.tendsto_nhds.mpr fun ε hε => ?_
          obtain ⟨K,hK⟩ := ht.2.2.2 ε hε
          filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (K + |x|))] with b hb
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht.2.1 x b).1]
          rw [Real.norm_eq_abs] at hb
          simpa using hK x (b-x) (by linarith [abs_sub_abs_le_abs_sub b x])
        simpa using hx.mul_const (sigDens ϕ x s lam)
    exact hlim.eventually (ge_mem_nhds ha)
  · push Not at h
    exact ⟨0, fun b => (h b).trans (integral_nonneg fun x => mul_nonneg (ht.2.1 x 0).1 (hn x))⟩
