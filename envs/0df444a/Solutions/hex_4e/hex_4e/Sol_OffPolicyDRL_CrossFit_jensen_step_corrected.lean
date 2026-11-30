-- Prove2me | solution 1 for OffPolicyDRL.CrossFit.jensen_step_corrected
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T19:25:42.28313+00:00
-- url     : https://prove2.me/submissions/b98c0dd7-1a10-488d-88de-f6ed6533d2d1

import Mathlib
import Definitions.hex_31.hex_d0.Def_OffPolicyDRL_CrossFit_Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit

private theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

private theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

private theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (k : ℕ) :
    IsMarkovKernel (M.toMDP.stepKernelPow M.πe k) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  induction k with
  | zero =>
    rw [MDP.stepKernelPow]
    infer_instance
  | succ k ih =>
    letI := ih
    rw [MDP.stepKernelPow, MDP.stepKernel]
    infer_instance

private theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

private theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2

private theorem q_measurable_bounded {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    Measurable M.q ∧ ∃ B : ℝ, ∀ x, ‖M.q x‖ ≤ B := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) (x : S × A) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hFm (k : ℕ) : Measurable (F k) := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    exact measurable_const.mul
      ((mean_measurable M hM).stronglyMeasurable.integral_kernel (κ := K k)).measurable
  constructor
  · change Measurable (fun x => ∑' k, F k x)
    exact Measurable.tsum hFm
  · refine ⟨∑' k, B k, ?_⟩
    intro x
    have hF (k : ℕ) : ‖F k x‖ ≤ B k := by
      letI : IsMarkovKernel (K k) := step_markov M hM k
      have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
        norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
      dsimp only [F, B]
      rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
      exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
    have hB : Summable B :=
      (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hsum : Summable (fun k => ‖F k x‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
    change ‖∑' k, F k x‖ ≤ ∑' k, B k
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem target_policy_domination {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cη : ℝ) (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη) :
    M.ν0b ⊗ₘ M.πe ≤ ENNReal.ofReal Cη • (M.ν0b ⊗ₘ M.πb) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun p : S × A => d p.1 p.2) :=
    Kernel.measurable_rnDeriv M.πe M.πb
  have hdensity : M.πb.withDensity d = M.πe :=
    Kernel.ext (fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s))
  letI : IsMarkovKernel (M.πb.withDensity d) := hdensity ▸ hM.markov_πe
  have hne : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≠ ∞ := by
    have hset : MeasurableSet {x : S × A | d x.1 x.2 ≠ ∞} :=
      (hd (measurableSet_singleton (∞ : ℝ≥0∞))).compl
    apply (Measure.ae_compProd_iff hset).2
    exact Eventually.of_forall fun s => Kernel.rnDeriv_ne_top M.πe M.πb (a := s)
  have hdom : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), d x.1 x.2 ≤ ENNReal.ofReal Cη := by
    filter_upwards [hne, hη] with x hx hbound
    rw [← ENNReal.ofReal_toReal hx]
    exact ENNReal.ofReal_le_ofReal hbound
  rw [← hdensity, Measure.compProd_withDensity hd, ← withDensity_const]
  exact withDensity_mono hdom

theorem _root_.solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (CS' Cη : ℝ) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (qh : S × A → ℝ) (hqh : Measurable qh) (hqhb : ∃ C : ℝ, ∀ x, |qh x| ≤ C) :
    √(∫ o, (M.vOf' qh o.2.2.2 - M.v o.2.2.2) ^ 2 ∂M.obsLaw) ≤
      √(CS' * Cη) * M.normSA (fun x => qh x - M.q x) := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let g (x : S × A) := qh x - M.q x
  let vdiff (s : S) := ∫ a, g (s, a) ∂M.πe s
  let next (o : S × A × ℝ × S) := o.2.2.2
  obtain ⟨hqm, B, hB⟩ := q_measurable_bounded M hM
  obtain ⟨C, hC⟩ := hqhb
  have hgm : Measurable g := hqh.sub hqm
  have hgn (x) : ‖g x‖ ≤ C + B := by
    exact (norm_sub_le _ _).trans (add_le_add (by simpa [Real.norm_eq_abs] using hC x) (hB x))
  have hsqn (x) : ‖g x ^ 2‖ ≤ (C + B) ^ 2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hgn x) _
  have hvd (s) : vdiff s = M.vOf' qh s - M.v s := by
    have hfirst : Integrable (fun a : A => qh (s,a)) (M.πe s) :=
      integ_bounded (hqh.comp measurable_prodMk_left)
        (fun a => by simpa [Real.norm_eq_abs] using hC (s,a))
    have hsecond : Integrable (fun a : A => M.q (s,a)) (M.πe s) :=
      integ_bounded (hqm.comp measurable_prodMk_left) (fun a => hB (s,a))
    exact integral_sub hfirst hsecond
  have hvdm : Measurable vdiff :=
    (hgm.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable
  have hvdn (s) : ‖vdiff s‖ ≤ C + B :=
    norm_integ_bounded (Eventually.of_forall fun a => hgn (s,a))
  have hsvd : Integrable (fun s => vdiff s ^ 2) M.ν0b := by
    apply integ_bounded (hvdm.pow_const 2) (C := (C + B) ^ 2)
    intro s
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hvdn s) _
  have hse : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πe) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hsb : Integrable (fun x => g x ^ 2) (M.ν0b ⊗ₘ M.πb) :=
    integ_bounded (hgm.pow_const 2) hsqn
  have hpoint (s) : vdiff s ^ 2 ≤ ∫ a, g (s,a) ^ 2 ∂M.πe s := by
    have hgs : Measurable (fun a => g (s,a)) := hgm.comp measurable_prodMk_left
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) :=
      (show Even (2 : ℕ) by decide).convexOn_pow
    exact hconv.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
      (Eventually.of_forall fun _ => Set.mem_univ _)
      (integ_bounded hgs (fun a => hgn (s,a)))
      (integ_bounded (hgs.pow_const 2) (fun a => hsqn (s,a)))
  have hstep : (∫ s, vdiff s ^ 2 ∂M.ν0b) ≤ ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe) := by
    rw [Measure.integral_compProd hse]
    exact integral_mono hsvd (hse.integral_compProd) hpoint
  have hηstep : (∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πe)) ≤
      Cη * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    have h := integral_mono_measure (target_policy_domination M hM Cη hη)
      (Eventually.of_forall fun x : S × A => sq_nonneg (g x))
      (hsb.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCη.le, smul_eq_mul] using h
  have hmnext : Measurable next := by fun_prop
  have hmap :
      (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) = ∫ s, vdiff s ^ 2 ∂(M.obsLaw.map next) :=
    (integral_map hmnext.aemeasurable (hvdm.pow_const 2).aestronglyMeasurable).symm
  have hCSstep : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤ CS' * ∫ s, vdiff s ^ 2 ∂M.ν0b := by
    rw [hmap]
    have h := integral_mono_measure hS'
      (Eventually.of_forall fun s => sq_nonneg (vdiff s))
      (hsvd.smul_measure ENNReal.ofReal_ne_top)
    simpa [integral_smul_measure, ENNReal.toReal_ofReal hCS'.le, smul_eq_mul] using h
  have hfin : (∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
      (CS' * Cη) * ∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb) := by
    rw [mul_assoc]
    exact hCSstep.trans (mul_le_mul_of_nonneg_left (hstep.trans hηstep) hCS'.le)
  simp only [← hvd]
  change √(∫ o, vdiff (next o) ^ 2 ∂M.obsLaw) ≤
    √(CS' * Cη) * √(∫ x, g x ^ 2 ∂(M.ν0b ⊗ₘ M.πb))
  simpa only [Real.sqrt_mul (mul_nonneg hCS'.le hCη.le)] using Real.sqrt_le_sqrt hfin

end OffPolicyDRL.CrossFit
