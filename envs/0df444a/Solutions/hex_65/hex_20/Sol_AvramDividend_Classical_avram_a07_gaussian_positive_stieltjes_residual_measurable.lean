-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_positive_stieltjes_residual_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T00:03:47.198421+00:00
-- url     : https://prove2.me/submissions/bb29334d-aa8c-4cde-873f-4a5336052b75

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Theorems.hex_21.hex_59.Thm_AvramDividend_Classical_avram_p3_g2_original_prepayment_riskProcess_joint_measurable
import Theorems.hex_bc.hex_08.Thm_AvramDividend_Classical_avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable
import Theorems.hex_76.hex_6b.Thm_AvramDividend_Classical_dividendMeasure_global_sfinite_kernel_exists
import Theorems.hex_e0.hex_89.Thm_AvramDividend_Classical_avram_gbB30_zero_nu_original_generator_exact
import Theorems.hex_d1.hex_2a.Thm_AvramDividend_Classical_avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
open Filter
open scoped Topology

open ProbabilityTheory

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0)
    (q : ℝ) (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ρ : Ω → ℝ≥0) (T : ℝ≥0)
    (hStop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hBound : ∀ ω, ρ ω ≤ T)
    (hInitial : ∀ ω, x - rightLimit D 0 ω ∈ Icc l u)
    (hActive : ∀ ω t, 0 < t → t < ρ ω →
      riskProcess X x D t ω ∈ Icc l u ∧
      (riskProcess X x D t ω - (rightLimit D t ω - D t ω)) ∈ Icc l u)
    (hTerminal : ∀ᵐ ω ∂P, 0 < ρ ω → riskProcess X x D (ρ ω) ω ∈ Icc l u) :
  let pre : ℝ≥0 → Ω → ℝ := riskProcess X x D
  let jump : ℝ≥0 → Ω → ℝ := fun t ω => rightLimit D t ω - D t ω
  let post : ℝ≥0 → Ω → ℝ := fun t ω => pre t ω - jump t ω
  let toll : Ω → ℝ → ℝ := fun ω s =>
    if jump s.toNNReal ω = 0 then deriv v (pre s.toNNReal ω)
    else (v (pre s.toNNReal ω) - v (post s.toNNReal ω)) / jump s.toNNReal ω
  let paid : Ω → ℝ → ℝ := fun ω s => Real.exp (-(q * s)) * toll ω s
  let finish : Ω → ℝ := fun ω =>
    if ρ ω = 0 then post (ρ ω) ω else pre (ρ ω) ω
  let driftTerm : Ω → ℝ → ℝ := fun ω s =>
    Real.exp (-(q * s)) * (X.generator v (pre s.toNNReal ω) - q * v (pre s.toNNReal ω))
  let clamp : ℝ → ℝ := fun y => max l (min u y)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => X.X t ω - (t : ℝ) * X.c
  let step : ℕ → ℝ≥0 := fun j => T / ((j + 1 : ℕ) : ℝ≥0)
  let left : ℕ → ℕ → ℝ≥0 := fun j i => (i : ℝ≥0) * step j
  let weight : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      Real.exp (-(q * (left j i : ℝ))) * deriv v (clamp (post (left j i) ω))
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j + 1),
    weight j i ω * (R (left j i + step j) ω - R (left j i) ω)
  let residual : Ω → ℝ := fun ω =>
    (Real.exp (-(q * (ρ ω : ℝ))) * v (finish ω) +
      (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω))) -
        v (post 0 ω) - (∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s)
  AEStronglyMeasurable residual P := by


  classical
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
  let v₀ : ℝ → ℝ := (Ioo a b).piecewise v (fun _ => 0)
  let v₁ : ℝ → ℝ := (Ioo a b).piecewise (deriv v) (fun _ => 0)
  let v₂ : ℝ → ℝ := (Ioo a b).piecewise (iteratedDeriv 2 v) (fun _ => 0)
  have hv₀ : Measurable v₀ :=
    hv.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  have hc₁ := hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hv₁ : Measurable v₁ :=
    hc₁.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  have hc₂ : ContinuousOn (iteratedDeriv 2 v) (Ioo a b) := by
    have hWithin : ContinuousOn (iteratedDerivWithin 2 v (Ioo a b)) (Ioo a b) :=
      hv.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
    apply hWithin.congr
    intro y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  have hv₂ : Measurable v₂ :=
    hc₂.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  have hband : Icc l u ⊆ Ioo a b :=
    fun y hy => ⟨hal.trans_le hy.1, hy.2.trans_lt hub⟩
  have hp : Measurable (fun z : ℝ≥0 × Ω => pre z.1 z.2) :=
    avram_p3_g2_original_prepayment_riskProcess_joint_measurable X x D hD
  have hz : Measurable (fun z : ℝ≥0 × Ω => post z.1 z.2) := by
    convert avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable X x D hD using 1
    funext z
    dsimp [post, pre, jump, riskProcess]
    ring
  have hρr := avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable ρ hStop
  have hρ : Measurable ρ := by
    convert hρr.real_toNNReal using 1
    funext ω
    simp
  have hpreR : Measurable (fun z : Ω × ℝ => pre z.2.toNNReal z.1) :=
    hp.comp ((Measurable.real_toNNReal measurable_snd).prodMk measurable_fst)
  have hpostR : Measurable (fun z : Ω × ℝ => post z.2.toNNReal z.1) :=
    hz.comp ((Measurable.real_toNNReal measurable_snd).prodMk measurable_fst)
  have hjumpR : Measurable (fun z : Ω × ℝ => jump z.2.toNNReal z.1) := by
    convert hpreR.sub hpostR using 1
    funext z
    dsimp [post]
    ring
  have hwin : MeasurableSet {z : Ω × ℝ | z.2 ∈ Ioo (0 : ℝ) (ρ z.1 : ℝ)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd (hρr.comp measurable_fst))
  let toll₀ (ω : Ω) (s : ℝ) :=
    if jump s.toNNReal ω = 0 then v₁ (pre s.toNNReal ω)
    else (v₀ (pre s.toNNReal ω) - v₀ (post s.toNNReal ω)) / jump s.toNNReal ω
  have htoll : Measurable (Function.uncurry toll₀) :=
    Measurable.ite (hjumpR (measurableSet_singleton 0)) (hv₁.comp hpreR)
      (((hv₀.comp hpreR).sub (hv₀.comp hpostR)).div hjumpR)
  let paid₀ (ω : Ω) (s : ℝ) := Real.exp (-(q * s)) * toll₀ ω s
  let drift₀ (ω : Ω) (s : ℝ) := Real.exp (-(q * s)) *
    (X.σ ^ 2 / 2 * v₂ (pre s.toNNReal ω) + X.c * v₁ (pre s.toNNReal ω) -
      q * v₀ (pre s.toNNReal ω))
  have hdisc : Measurable (fun z : Ω × ℝ => Real.exp (-(q * z.2))) :=
    Real.measurable_exp.comp ((measurable_const.mul measurable_snd).neg)
  have hpaid : Measurable (Function.uncurry paid₀) := hdisc.mul htoll
  have hdrift : Measurable (Function.uncurry drift₀) :=
    hdisc.mul (((measurable_const.mul (hv₂.comp hpreR)).add
      (measurable_const.mul (hv₁.comp hpreR))).sub (measurable_const.mul (hv₀.comp hpreR)))
  obtain ⟨κ, hκ, hκeq⟩ := dividendMeasure_global_sfinite_kernel_exists D hD
  let _ : IsSFiniteKernel κ := hκ
  have hkernel (f : Ω → ℝ → ℝ) (hf : Measurable (Function.uncurry f))
      (k : Kernel Ω ℝ) [IsSFiniteKernel k] :
      Measurable (fun ω => ∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), f ω s ∂k ω) := by
    let F : Ω × ℝ → ℝ := {z | z.2 ∈ Ioo (0 : ℝ) (ρ z.1 : ℝ)}.indicator (Function.uncurry f)
    have hF : Measurable F := hf.indicator hwin
    have hF' : StronglyMeasurable (Function.uncurry (fun ω s => F (ω,s))) :=
      hF.stronglyMeasurable
    have hI : StronglyMeasurable (fun ω => ∫ s, F (ω,s) ∂k ω) :=
      hF'.integral_kernel_prod_right
    have heq : (fun ω => ∫ s, F (ω,s) ∂k ω) =
        (fun ω => ∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), f ω s ∂k ω) := by
      funext ω
      change (∫ s, (Ioo (0 : ℝ) (ρ ω : ℝ)).indicator (f ω) s ∂k ω) = _
      exact integral_indicator measurableSet_Ioo
    rw [← heq]
    exact hI.measurable
  have hpI := hkernel paid₀ hpaid κ
  have hdI := hkernel drift₀ hdrift (Kernel.const Ω volume)
  have hpaidEq (ω : Ω) : (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid₀ ω s ∂κ ω) =
      ∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω) := by
    rw [hκeq ω]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have ha := hActive ω s.toNNReal (Real.toNNReal_pos.mpr hs.1)
      (by exact_mod_cast (show (s.toNNReal : ℝ) < (ρ ω : ℝ) from
        by simpa [Real.coe_toNNReal, max_eq_left hs.1.le] using hs.2))
    have hpre : pre s.toNNReal ω ∈ Ioo a b := hband ha.1
    have hpost : post s.toNNReal ω ∈ Ioo a b := hband ha.2
    simp [paid₀, toll₀, paid, toll, v₀, v₁, Set.piecewise, hpre.1, hpre.2, hpost.1, hpost.2]
  have hdriftEq (ω : Ω) : (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), drift₀ ω s ∂volume) =
      ∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s := by
    rw [integral_Ico_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    have ha := hActive ω s.toNNReal (Real.toNNReal_pos.mpr hs.1)
      (by exact_mod_cast (show (s.toNNReal : ℝ) < (ρ ω : ℝ) from
        by simpa [Real.coe_toNNReal, max_eq_left hs.1.le] using hs.2))
    have hpre : pre s.toNNReal ω ∈ Ioo a b := hband ha.1
    rw [show driftTerm ω s = Real.exp (-(q * s)) *
      (X.generator v (pre s.toNNReal ω) - q * v (pre s.toNNReal ω)) from rfl]
    rw [(avram_gbB30_zero_nu_original_generator_exact X hν v (pre s.toNNReal ω)).2]
    simp [drift₀, v₀, v₁, v₂, Set.piecewise, hpre.1, hpre.2]
  have hpost0 (ω : Ω) : post 0 ω ∈ Icc l u := by
    simpa [post, pre, jump, riskProcess, X.X_zero, hD.1] using hInitial ω
  have hf : Measurable finish := Measurable.ite (hρ (measurableSet_singleton 0))
    (hz.comp (hρ.prodMk measurable_id)) (hp.comp (hρ.prodMk measurable_id))
  have hpost0m : Measurable (fun ω => post 0 ω) :=
    hz.comp (measurable_const.prodMk measurable_id)
  let res₀ (ω : Ω) := Real.exp (-(q * (ρ ω : ℝ))) * v₀ (finish ω) +
    (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid₀ ω s ∂κ ω) -
    v₀ (post 0 ω) - (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), drift₀ ω s ∂volume)
  have hm : Measurable res₀ :=
    ((((Real.measurable_exp.comp ((measurable_const.mul hρr).neg)).mul
      (hv₀.comp hf)).add hpI).sub (hv₀.comp hpost0m)).sub hdI
  apply hm.aestronglyMeasurable.congr
  filter_upwards [hTerminal] with ω ht
  have hfin : finish ω ∈ Icc l u := by
    by_cases h : ρ ω = 0
    · simpa [finish, h] using hpost0 ω
    · simpa [finish, h] using ht (bot_lt_iff_ne_bot.mpr h)
  simp only [res₀, residual, hpaidEq, hdriftEq, v₀,
    Set.piecewise_eq_of_mem (Ioo a b) _ _ (hband hfin),
    Set.piecewise_eq_of_mem (Ioo a b) _ _ (hband (hpost0 ω))]
