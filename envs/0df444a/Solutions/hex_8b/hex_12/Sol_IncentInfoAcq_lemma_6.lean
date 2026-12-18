-- Prove2me | solution 1 for IncentInfoAcq.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:40:28.022425+00:00
-- url     : https://prove2.me/submissions/51193f9d-022c-4c86-a0f0-dfcd16d98240

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem
import Definitions.hex_58.hex_7d.Def_IncentInfoAcq_Elasticity


open IncentInfoAcq MeasureTheory Set Filter Topology

private lemma density_integrable {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {l : ℝ} (hl : 0 < l)
    (s : ℝ) : Integrable (fun x => sigDens ϕ x s l) :=
  ((hϕ.2.2.1.comp_mul_left' hl.ne').comp_sub_right s).const_mul l

private lemma precision_at {F c : ℝ → ℝ} {l : ℝ}
    (h : IsGreatest {μ | IsBestPrecision F c μ} l) :
    precisionOf F c = if 0 ≤ F l - c l then l else 0 := by
  classical
  unfold precisionOf
  split
  · rename_i he
    obtain ⟨hmax,hpay⟩ := Classical.choose_spec he
    have hle := hmax.unique h
    rw [hle] at hpay ⊢
    exact (if_pos hpay).symm
  · rename_i he
    exact (if_neg (fun hp => he ⟨l,h,hp⟩)).symm

private lemma rising_density {ϕ : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) {l x : ℝ}
    (h : l * |x| < etaInv ϕ 1) : MonotoneOn (fun u => sigDens ϕ x 0 u) (Icc 0 l) := by
  have heq : (fun u => sigDens ϕ x 0 u) = fun u => u * ϕ (u * |x|) := by
    funext u
    rcases le_total 0 x with hx|hx
    · simp [sigDens, abs_of_nonneg hx]
    · simp [sigDens, abs_of_nonpos hx, hϕ.2.2.2.2.1]
  rw [heq]
  have hd (u : ℝ) : HasDerivAt (fun v => v * ϕ (v * |x|))
      (ϕ (u * |x|) + u * (deriv ϕ (u * |x|) * |x|)) u := by
    have h' := (hasDerivAt_id' u).mul (((hϕ.1.differentiable one_ne_zero) (u * |x|)).hasDerivAt.comp u
      ((hasDerivAt_id' u).mul_const |x|))
    simp only [one_mul] at h'
    exact h'
  have hf : Differentiable ℝ (fun v => v * ϕ (v * |x|)) := fun u => (hd u).differentiableAt
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf.continuous.continuousOn hf.differentiableOn
  intro u hu
  obtain ⟨hu0,hul⟩ := mem_Icc.mp (interior_subset hu)
  have hη : eta ϕ (u * |x|) ≤ ((1 : ℝ) : EReal) := by
    by_contra! hgt
    have hh : etaInv ϕ 1 ≤ u * |x| := csInf_le ⟨0, fun _ hy => hy.1⟩ ⟨mul_nonneg hu0 (abs_nonneg _),hgt⟩
    exact h.not_ge (hh.trans (mul_le_mul_of_nonneg_right hul (abs_nonneg _)))
  have hp : 0 < ϕ (u * |x|) := by
    refine (hϕ.2.1 _).lt_of_ne ?_
    intro hz
    rw [eta, if_pos hz.symm] at hη
    exact (EReal.coe_lt_top 1).not_ge hη
  rw [eta, if_neg hp.ne', EReal.coe_le_coe_iff, etaReal, div_le_iff₀ hp] at hη
  rw [(hd u).deriv]
  linarith

private lemma weighted_integral {ϕ t : ℝ → ℝ} (hϕ : IsSignalDensity ϕ) (ht : IsAdmissible t)
    {u : ℝ} (hu : 0 ≤ u) : Integrable (fun x => t x * sigDens ϕ x 0 u) ∧
      Ehat ϕ u t = ∫ x, t x * sigDens ϕ x 0 u := by
  rcases hu.eq_or_lt with hz|hp
  · simp [← hz, Ehat, sigDens]
  refine ⟨?_, by simp [Ehat, hp, reportPayoff]⟩
  refine (density_integrable hϕ hp 0).mono' (ht.1.aestronglyMeasurable.mul (density_integrable hϕ hp 0).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  have hn : 0 ≤ sigDens ϕ x 0 u := mul_nonneg hu (hϕ.2.1 _)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht.2.1 x).1 hn)]
  exact mul_le_of_le_one_left hn (ht.2.1 x).2

theorem solution (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (hIEA : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hc : LowerSemicontinuousOn c (Set.Ici 0)) (hwp : WellPosedHat ϕ c)
    (tb : ℝ → ℝ) (htb : IsAdmissible tb) (hsym : ∀ x, tb (-x) = tb x) :
    inducedPrecisionHat ϕ c tb ≤
      inducedPrecisionHat ϕ c
        (fun x => if inducedPrecisionHat ϕ c tb * |x| < etaInv ϕ 1 then 1 else tb x) := by
  classical
  let l := inducedPrecisionHat ϕ c tb
  let t := fun x => if l * |x| < etaInv ϕ 1 then 1 else tb x
  change l ≤ inducedPrecisionHat ϕ c t
  by_cases hpos : 0 < l
  swap
  · apply (not_lt.mp hpos).trans
    unfold inducedPrecisionHat precisionOf
    split
    · rename_i he
      exact (Classical.choose_spec he).1.1.1
    · exact le_rfl
  obtain ⟨v,hv⟩ := hwp tb htb
  have hpay : 0 ≤ Ehat ϕ v tb - c v := by
    by_contra h
    have he : l = 0 := (precision_at hv).trans (if_neg h)
    exact hpos.ne' he
  have heq : l = v := (precision_at hv).trans (if_pos hpay)
  have hbest : IsBestPrecision (fun u => Ehat ϕ u tb) c l := heq.symm ▸ hv.1
  rw [← heq] at hpay
  have ht : IsAdmissible t := by
    refine ⟨Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const htb.1, ?_, ?_⟩
    · intro x
      unfold t
      split
      · exact ⟨zero_le_one, le_rfl⟩
      · exact htb.2.1 x
    · apply htb.2.2.congr'
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (etaInv ϕ 1 / l))] with x hx
      rw [Real.norm_eq_abs] at hx
      exact (if_neg (not_lt.mpr ((div_le_iff₀' hpos).mp hx))).symm
  have hle (x : ℝ) : tb x ≤ t x := by
    unfold t
    split
    · exact (htb.2.1 x).2
    · exact le_rfl
  have hgain (u : ℝ) (hu : 0 ≤ u) : Ehat ϕ u t - Ehat ϕ u tb =
      ∫ x, (t x - tb x) * sigDens ϕ x 0 u := by
    obtain ⟨hi,hi'⟩ := weighted_integral hϕ ht hu
    obtain ⟨hj,hj'⟩ := weighted_integral hϕ htb hu
    simp only [hi',hj',sub_mul,integral_sub hi hj]
  have hi (u : ℝ) (hu : 0 ≤ u) : Integrable (fun x => (t x - tb x) * sigDens ϕ x 0 u) := by
    simp only [sub_mul]
    exact (weighted_integral hϕ ht hu).1.sub (weighted_integral hϕ htb hu).1
  have hpay' : 0 ≤ Ehat ϕ l t - c l := by
    have h : 0 ≤ Ehat ϕ l t - Ehat ϕ l tb := by
      rw [hgain l hpos.le]
      exact integral_nonneg fun x => mul_nonneg (sub_nonneg.mpr (hle x)) (mul_nonneg hpos.le (hϕ.2.1 _))
    linarith
  obtain ⟨u,hu⟩ := hwp t ht
  have hu' : IsBestPrecision (fun w => Ehat ϕ w t) c u := hu.1
  have hmax : Ehat ϕ l t - c l ≤ Ehat ϕ u t - c u := hu'.2 l hpos.le
  unfold inducedPrecisionHat
  rw [precision_at hu, if_pos (hpay'.trans hmax)]
  by_contra! hlt
  have hg : Ehat ϕ u t - Ehat ϕ u tb ≤ Ehat ϕ l t - Ehat ϕ l tb := by
    rw [hgain u hu'.1, hgain l hpos.le]
    apply integral_mono (hi u hu'.1) (hi l hpos.le)
    intro x
    by_cases hx : l * |x| < etaInv ϕ 1
    · exact mul_le_mul_of_nonneg_left (rising_density hϕ hx ⟨hu'.1,hlt.le⟩ ⟨hpos.le,le_rfl⟩ hlt.le)
        (sub_nonneg.mpr (hle x))
    · simp [t,hx]
  apply hlt.not_ge
  apply hu.2
  refine ⟨hpos.le,fun w hw => (hu'.2 w hw).trans ?_⟩
  have hb : Ehat ϕ u tb - c u ≤ Ehat ϕ l tb - c l := hbest.2 u hu'.1
  dsimp only
  linarith
