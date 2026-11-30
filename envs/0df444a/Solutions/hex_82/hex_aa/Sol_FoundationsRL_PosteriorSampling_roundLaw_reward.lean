-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.roundLaw_reward
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:28:58.536929+00:00
-- url     : https://prove2.me/submissions/e65ae93f-1404-4e77-bc7a-1630699f3f99

import Mathlib
import Definitions.hex_76.hex_6e.Def_FoundationsRL_PosteriorSampling_roundLaw
import Theorems.hex_fc.hex_25.Thm_FoundationsRL_PosteriorSampling_jointLaw_fst
import Theorems.hex_b5.hex_78.Thm_FoundationsRL_PosteriorSampling_roundJoint_eq
import Theorems.hex_fa.hex_b6.Thm_FoundationsRL_PosteriorSampling_roundJoint_fst

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace PSA_rew

variable {A : ℕ}

/-- The map from (model, history) × round to (history, round outcome). -/
noncomputable def F (sel : OptimalSelection A) {t : ℕ} :
    (BanditModel A × BanditHistory A t) × (Fin A × ℝ) → BanditHistory A t × RoundOutcome A :=
  fun x => (x.1.2, (x.2.1, x.2.2, sel.toFun x.1.1, (fun a => meanReward x.1.1 a : Fin A → ℝ)))

lemma measurable_F (sel : OptimalSelection A) {t : ℕ} : Measurable (F sel (t := t)) :=
  (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).prodMk
      ((sel.measurable.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_meanVec.comp (measurable_fst.comp measurable_fst)))))

def Good (A : ℕ) : Set (BanditModel A) := {M | ∀ a, M.1 a (Set.Icc 0 1) = 1}

lemma measurableSet_good : MeasurableSet (Good A) := by
  rw [Good, Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => ?_
  have hc : Measurable fun M : BanditModel A => M.1 a :=
    (measurable_pi_apply a).comp measurable_subtype_coe
  exact (Measure.measurable_coe measurableSet_Icc).comp hc (measurableSet_singleton 1)

lemma ae_good_icc (ν : Measure ℝ) [IsProbabilityMeasure ν] (h1 : ν (Set.Icc 0 1) = 1) :
    ∀ᵐ r ∂ν, r ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]
  have : ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff measurableSet_Icc]; exact h1
  simpa [Set.compl_def] using this

lemma mean_mem_Icc (ν : Measure ℝ) [IsProbabilityMeasure ν] (h1 : ν (Set.Icc 0 1) = 1) :
    ∫ r, r ∂ν ∈ Set.Icc (0 : ℝ) 1 := by
  have hae := ae_good_icc ν h1
  constructor
  · exact integral_nonneg_of_ae (hae.mono fun r hr => hr.1)
  · have hint : Integrable (fun r : ℝ => r) ν := by
      refine Integrable.of_bound (C := 1) (by fun_prop) ?_
      filter_upwards [hae] with r hr
      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hr.1, hr.2]
    calc ∫ r, r ∂ν ≤ ∫ _r, (1 : ℝ) ∂ν := integral_mono_ae hint (integrable_const _)
          (hae.mono fun r hr => hr.2)
      _ = 1 := by simp

lemma good_mean {M : BanditModel A} (hM : M ∈ Good A) (a : Fin A) :
    meanReward M a ∈ Set.Icc (0 : ℝ) 1 := by
  haveI := (M.2 a).1
  exact mean_mem_Icc _ (hM a)

lemma ae_good (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (hμ : RewardsInUnitInterval μ)
    (π : BanditPolicy A) (t : ℕ) : ∀ᵐ p ∂jointLaw μ π t, p.1 ∈ Good A := by
  have h1 : ∀ᵐ M ∂(jointLaw μ π t).map Prod.fst, M ∈ Good A := by
    rw [jointLaw_fst]; exact hμ
  exact ae_of_ae_map measurable_fst.aemeasurable h1

lemma step_apply {t : ℕ} (K : Kernel (BanditHistory A t) (Fin A)) [IsMarkovKernel K]
    (p : BanditModel A × BanditHistory A t) {f : Fin A × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂(stepKernel K p) = ∫⁻ b, ∫⁻ c, f (b, c) ∂(p.1.1 b) ∂(K p.2) := by
  rw [stepKernel, Kernel.lintegral_compProd _ _ _ hf]
  rfl

/-- Disintegration: a set-lintegral of the inner round integral equals an integral over the
one-step law. -/
lemma setLIntegral_roundLaw [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ]
    (sel : OptimalSelection A) (π : BanditPolicy A) (t : ℕ)
    (f : RoundOutcome A → ℝ≥0∞) (hf : Measurable f) (U : Set (BanditHistory A t))
    (hU : MeasurableSet U) :
    ∫⁻ h in U, ∫⁻ z, f z ∂roundLaw μ sel π t h ∂histLaw μ π t =
      ∫⁻ x, U.indicator (fun _ => (1 : ℝ≥0∞)) (F sel x).1 * f (F sel x).2
        ∂(jointLaw μ π t ⊗ₘ stepKernel (π.select t)) := by
  have hd : histLaw μ π t ⊗ₘ roundLaw μ sel π t = roundJoint μ sel π t := by
    rw [← roundJoint_fst μ sel π t, roundLaw]
    exact Measure.disintegrate _ _
  have hg : Measurable fun x : BanditHistory A t × RoundOutcome A =>
      U.indicator (fun _ => (1 : ℝ≥0∞)) x.1 * f x.2 :=
    ((measurable_const.indicator hU).comp measurable_fst).mul (hf.comp measurable_snd)
  have e1 : ∫⁻ x, U.indicator (fun _ => (1 : ℝ≥0∞)) x.1 * f x.2 ∂roundJoint μ sel π t =
      ∫⁻ x, U.indicator (fun _ => (1 : ℝ≥0∞)) (F sel x).1 * f (F sel x).2
        ∂(jointLaw μ π t ⊗ₘ stepKernel (π.select t)) := by
    rw [roundJoint_eq]
    exact lintegral_map hg (measurable_F sel)
  rw [← e1, ← hd, Measure.lintegral_compProd hg, ← lintegral_indicator hU]
  refine lintegral_congr fun h => ?_
  by_cases hh : h ∈ U
  · simp [hh]
  · simp [hh]

lemma conv (ν : Measure (RoundOutcome A)) [IsProbabilityMeasure ν] (S : Set (RoundOutcome A))
    (hS : MeasurableSet S) (φ : RoundOutcome A → ℝ) (hφ : Measurable φ)
    (h01 : ∀ᵐ z ∂ν, φ z ∈ Set.Icc (0 : ℝ) 1) :
    ∫ z in S, φ z ∂ν = (∫⁻ z, ENNReal.ofReal (S.indicator (fun z => min (φ z) 1) z) ∂ν).toReal := by
  rw [← integral_indicator hS, integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [h01] with z hz
    by_cases hzS : z ∈ S
    · simp [Set.indicator_of_mem hzS, min_eq_left hz.2]
    · simp [Set.indicator_of_notMem hzS]
  · filter_upwards [h01] with z hz
    show (0 : ℝ) ≤ S.indicator φ z
    by_cases hzS : z ∈ S
    · simp [Set.indicator_of_mem hzS, hz.1]
    · simp [Set.indicator_of_notMem hzS]
  · exact (hφ.indicator hS).aestronglyMeasurable

lemma measurableSet_S (a a' : Fin A) :
    MeasurableSet {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} :=
  (measurable_fst (measurableSet_singleton a)).inter
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)) (measurableSet_singleton a'))

end PSA_rew

open PSA_rew in
theorem solution {A : ℕ} [NeZero A] (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A) (hμ : RewardsInUnitInterval μ) (π : BanditPolicy A) (t : ℕ) :
    ∀ᵐ h ∂histLaw μ π t,
      roundLaw μ sel π t h {z | z.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a, z.2.2.2 a ∈ Set.Icc (0 : ℝ) 1} = 1 ∧
      ∀ a a' : Fin A, ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}, z.2.1 ∂roundLaw μ sel π t h =
        ∫ z in {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}, z.2.2.2 a ∂roundLaw μ sel π t h := by
  set C : Set (RoundOutcome A) :=
    {z | z.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ a, z.2.2.2 a ∈ Set.Icc (0 : ℝ) 1} with hC
  have hCeq : C = {z : RoundOutcome A | z.2.1 ∈ Set.Icc (0 : ℝ) 1} ∩
      ⋂ a, {z : RoundOutcome A | z.2.2.2 a ∈ Set.Icc (0 : ℝ) 1} := by
    ext z; simp [hC]
  have hCm : MeasurableSet C := by
    rw [hCeq]
    refine ((measurable_fst.comp measurable_snd) measurableSet_Icc).inter ?_
    exact MeasurableSet.iInter fun a =>
      ((measurable_pi_apply a).comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))
        measurableSet_Icc
  have hmF : ∀ (U : Set (BanditHistory A t)) (f : RoundOutcome A → ℝ≥0∞), MeasurableSet U →
      Measurable f → Measurable fun x : (BanditModel A × BanditHistory A t) × (Fin A × ℝ) =>
        U.indicator (fun _ => (1 : ℝ≥0∞)) (F sel x).1 * f (F sel x).2 := fun U f hU hf =>
    ((measurable_const.indicator hU).comp (measurable_fst.comp (measurable_F sel))).mul
      (hf.comp (measurable_snd.comp (measurable_F sel)))
  have hmF2 : ∀ (U : Set (BanditHistory A t)) (f : RoundOutcome A → ℝ≥0∞), MeasurableSet U →
      Measurable f → ∀ p : BanditModel A × BanditHistory A t,
      Measurable fun y : Fin A × ℝ =>
        U.indicator (fun _ => (1 : ℝ≥0∞)) (F sel (p, y)).1 * f (F sel (p, y)).2 :=
    fun U f hU hf p => (hmF U f hU hf).comp (measurable_const.prodMk measurable_id)
  -- Part 1: the support.
  have part1 : ∀ᵐ h ∂histLaw μ π t, roundLaw μ sel π t h C = 1 := by
    have key : ∫⁻ h in Set.univ, ∫⁻ z, Cᶜ.indicator (fun _ => (1 : ℝ≥0∞)) z
        ∂roundLaw μ sel π t h ∂histLaw μ π t = 0 := by
      rw [setLIntegral_roundLaw μ sel π t _ (measurable_const.indicator hCm.compl) _
        MeasurableSet.univ, Measure.lintegral_compProd (hmF _ _ MeasurableSet.univ
          (measurable_const.indicator hCm.compl))]
      have hz : ∀ᵐ p ∂jointLaw μ π t, ∫⁻ y, Set.univ.indicator (fun _ => (1 : ℝ≥0∞)) (F sel (p, y)).1 *
          Cᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (F sel (p, y)).2 ∂(stepKernel (π.select t) p) = 0 := by
        filter_upwards [ae_good μ hμ π t] with p hp
        rw [step_apply _ _ (hmF2 _ _ MeasurableSet.univ (measurable_const.indicator hCm.compl) p)]
        have : ∀ b, ∫⁻ c, Set.univ.indicator (fun _ => (1 : ℝ≥0∞)) (F sel (p, (b, c))).1 *
            Cᶜ.indicator (fun _ => (1 : ℝ≥0∞)) (F sel (p, (b, c))).2 ∂(p.1.1 b) = 0 := by
          intro b
          haveI := (p.1.2 b).1
          refine le_antisymm ?_ bot_le
          calc _ ≤ ∫⁻ c, (Set.Icc (0 : ℝ) 1)ᶜ.indicator (fun _ => (1 : ℝ≥0∞)) c ∂(p.1.1 b) := by
                refine lintegral_mono fun c => ?_
                by_cases hc : c ∈ Set.Icc (0 : ℝ) 1
                · have : (F sel (p, (b, c))).2 ∈ C := ⟨hc, fun a => good_mean hp a⟩
                  simp [Set.indicator_apply, this]
                · simp only [Set.indicator_apply, Set.mem_univ, if_true, one_mul,
                    Set.mem_compl_iff, hc, not_false_eq_true]
                  split_ifs <;> simp
            _ = 0 := by
                rw [lintegral_indicator_const measurableSet_Icc.compl, one_mul,
                  prob_compl_eq_zero_iff measurableSet_Icc]
                exact hp b
        exact (lintegral_congr fun b => this b).trans lintegral_zero
      rw [lintegral_congr_ae hz, lintegral_zero]
    rw [Measure.restrict_univ, lintegral_eq_zero_iff
      ((measurable_const.indicator hCm.compl).lintegral_kernel)] at key
    filter_upwards [key] with h hh
    have : roundLaw μ sel π t h Cᶜ = 0 := by
      rwa [lintegral_indicator_const hCm.compl, one_mul] at hh
    rwa [prob_compl_eq_zero_iff hCm] at this
  -- Part 2: the conditional means.
  have part2 : ∀ a a' : Fin A, ∀ᵐ h ∂histLaw μ π t,
      ∫⁻ z, ENNReal.ofReal ({z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}.indicator
          (fun z => min z.2.1 1) z) ∂roundLaw μ sel π t h =
      ∫⁻ z, ENNReal.ofReal ({z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}.indicator
          (fun z => min (z.2.2.2 a) 1) z) ∂roundLaw μ sel π t h := by
    intro a a'
    set S := {z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'} with hSdef
    have hS : MeasurableSet S := measurableSet_S a a'
    have hφ1 : Measurable fun z : RoundOutcome A =>
        ENNReal.ofReal (S.indicator (fun z => min z.2.1 1) z) :=
      ((Measurable.min (measurable_fst.comp measurable_snd) measurable_const).indicator hS).ennreal_ofReal
    have hφ2 : Measurable fun z : RoundOutcome A =>
        ENNReal.ofReal (S.indicator (fun z => min (z.2.2.2 a) 1) z) :=
      ((Measurable.min ((measurable_pi_apply a).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd))) measurable_const).indicator
          hS).ennreal_ofReal
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hφ1.lintegral_kernel
      hφ2.lintegral_kernel fun U hU _ => ?_
    rw [setLIntegral_roundLaw μ sel π t _ hφ1 U hU, setLIntegral_roundLaw μ sel π t _ hφ2 U hU,
      Measure.lintegral_compProd (hmF U _ hU hφ1), Measure.lintegral_compProd (hmF U _ hU hφ2)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good μ hμ π t] with p hp
    rw [step_apply _ _ (hmF2 U _ hU hφ1 p), step_apply _ _ (hmF2 U _ hU hφ2 p)]
    refine lintegral_congr fun b => ?_
    haveI := (p.1.2 b).1
    by_cases hb : b = a ∧ sel.toFun p.1 = a'
    · obtain ⟨rfl, hb2⟩ := hb
      have hmem : ∀ c : ℝ, (F sel (p, (b, c))).2 ∈ S := fun c => ⟨rfl, hb2⟩
      simp only [Set.indicator_of_mem (hmem _)]
      simp only [F]
      rw [lintegral_const_mul (f := fun c : ℝ => ENNReal.ofReal (min c 1)) _
          ((Measurable.min measurable_id measurable_const).ennreal_ofReal),
        lintegral_const_mul _ measurable_const]
      congr 1
      have hae := ae_good_icc (p.1.1 b) (hp b)
      have hmean := good_mean hp b
      rw [lintegral_const, measure_univ, mul_one]
      change ∫⁻ c, ENNReal.ofReal (min c 1) ∂(p.1.1 b) = ENNReal.ofReal (min (meanReward p.1 b) 1)
      rw [min_eq_left hmean.2, meanReward,
        ofReal_integral_eq_lintegral_ofReal (p.1.2 b).2 (hae.mono fun c hc => hc.1)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with c hc
      rw [min_eq_left hc.2]
    · have hmem : ∀ c : ℝ, (F sel (p, (b, c))).2 ∉ S := fun c h => hb ⟨h.1, h.2⟩
      simp only [Set.indicator_of_notMem (hmem _), ENNReal.ofReal_zero, mul_zero]
  have part2' : ∀ᵐ h ∂histLaw μ π t, ∀ a a' : Fin A,
      ∫⁻ z, ENNReal.ofReal ({z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}.indicator
          (fun z => min z.2.1 1) z) ∂roundLaw μ sel π t h =
      ∫⁻ z, ENNReal.ofReal ({z : RoundOutcome A | z.1 = a ∧ z.2.2.1 = a'}.indicator
          (fun z => min (z.2.2.2 a) 1) z) ∂roundLaw μ sel π t h := by
    rw [ae_all_iff]; intro a; rw [ae_all_iff]; exact part2 a
  filter_upwards [part1, part2'] with h h1 h2
  refine ⟨h1, fun a a' => ?_⟩
  have hC' : ∀ᵐ z ∂roundLaw μ sel π t h, z ∈ C := by
    rw [ae_iff]
    have : roundLaw μ sel π t h Cᶜ = 0 := by rwa [prob_compl_eq_zero_iff hCm]
    simpa [Set.compl_def] using this
  rw [conv _ _ (measurableSet_S a a') (fun z => z.2.1) (measurable_fst.comp measurable_snd)
      (hC'.mono fun z hz => hz.1),
    conv _ _ (measurableSet_S a a') (fun z => z.2.2.2 a) ((measurable_pi_apply a).comp
        (measurable_snd.comp (measurable_snd.comp measurable_snd)))
      (hC'.mono fun z hz => hz.2 a), h2 a a']
