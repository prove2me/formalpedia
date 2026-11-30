-- Prove2me | solution 1 for OffPolicyDRL.CrossFit.term_30_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-29T23:38:06.357125+00:00
-- url     : https://prove2.me/submissions/eadeec0e-e63a-41ed-ba07-6fc8997ebd93

import Definitions.hex_31.hex_d0.Def_OffPolicyDRL_CrossFit_Model

set_option autoImplicit false

section OccupancyPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

-- Bounded integrals and Markov powers reused from the accepted variance packet.
theorem integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

theorem norm_integ_bounded {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} {C : ℝ}
    (hC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) : ‖∫ x, f x ∂μ‖ ≤ C := by
  simpa [Measure.real] using norm_integral_le_of_norm_le_const hC

theorem step_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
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

theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : Measurable M.toMDP.meanReward := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  exact (stronglyMeasurable_id.integral_kernel (κ := M.Rw)).measurable

theorem mean_norm_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    ‖M.toMDP.meanReward x‖ ≤ M.Rmax := by
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  apply norm_integ_bounded (μ := M.Rw x)
  have hm : ∀ᵐ r ∂M.Rw x, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem x
  filter_upwards [hm] with r hr
  rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2


variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def stateAction (t : ℕ) : Measure (S × A) := M.margSA M.ν0e M.πe t
noncomputable def stateOnly (t : ℕ) : Measure S := M.margS M.ν0e M.πe t

include hM in
theorem stateAction_prob (t : ℕ) : IsProbabilityMeasure (stateAction M t) := by
  letI := hM.markov_πe
  letI := hM.prob_ν0e
  letI := step_markov M hM t
  unfold stateAction MDP.margSA
  infer_instance

include hM in
theorem stateOnly_prob (t : ℕ) : IsProbabilityMeasure (stateOnly M t) := by
  letI := stateAction_prob M hM t
  change IsProbabilityMeasure ((stateAction M t).map Prod.fst)
  exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable

theorem stateAction_zero : stateAction M 0 = M.ν0e ⊗ₘ M.πe := by
  simp [stateAction, MDP.margSA, MDP.stepKernelPow, Measure.id_comp]

include hM in
theorem stateAction_succ (t : ℕ) :
    stateAction M (t+1) = (M.P ∘ₘ stateAction M t) ⊗ₘ M.πe := by
  letI := hM.bounded.markov_P
  letI := hM.markov_πe
  letI := stateAction_prob M hM t
  calc
    _ = (Kernel.id ×ₖ M.πe) ∘ₘ (M.P ∘ₘ stateAction M t) := by
      rw [Measure.comp_assoc]
      unfold stateAction MDP.margSA
      rw [MDP.stepKernelPow, MDP.stepKernel, Measure.comp_assoc]
    _ = _ := (Measure.compProd_eq_comp_prod _ _).symm

include hM in
theorem stateOnly_zero : stateOnly M 0 = M.ν0e := by
  letI := hM.prob_ν0e
  letI := hM.markov_πe
  change (stateAction M 0).fst = M.ν0e
  rw [stateAction_zero, Measure.fst_compProd]

include hM in
theorem stateOnly_succ (t : ℕ) : stateOnly M (t+1) = M.P ∘ₘ stateAction M t := by
  letI := hM.bounded.markov_P
  letI := hM.markov_πe
  letI := stateAction_prob M hM t
  change (stateAction M (t+1)).fst = _
  rw [stateAction_succ M hM, Measure.fst_compProd]

include hM in
theorem stateAction_disintegrate (t : ℕ) : stateAction M t = stateOnly M t ⊗ₘ M.πe := by
  cases t with
  | zero => rw [stateOnly_zero M hM, stateAction_zero]
  | succ t => rw [stateOnly_succ M hM, stateAction_succ M hM]

noncomputable def weights (t : ℕ) : ENNReal := ENNReal.ofReal (M.γ ^ t)
noncomputable def scale : ENNReal := ENNReal.ofReal (1-M.γ)
noncomputable def stateSeries : Measure S := Measure.sum fun t => weights M t • stateOnly M t

include hM in
theorem weights_succ (t : ℕ) : weights M (t+1) = weights M t * ENNReal.ofReal M.γ := by
  unfold weights
  rw [pow_succ, ENNReal.ofReal_mul (pow_nonneg hM.γ_nonneg _)]

include hM in
theorem stateSeries_mass : stateSeries M Set.univ = (scale M)⁻¹ := by
  have hprob (t : ℕ) : stateOnly M t Set.univ = 1 := (stateOnly_prob M hM t).measure_univ
  simp only [stateSeries, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul,
    hprob, mul_one, weights, ENNReal.ofReal_pow hM.γ_nonneg]
  rw [ENNReal.tsum_geometric, scale, ENNReal.ofReal_sub _ hM.γ_nonneg, ENNReal.ofReal_one]

include hM in
theorem stateSeries_finite : IsFiniteMeasure (stateSeries M) := by
  constructor
  rw [stateSeries_mass M hM]
  exact lt_of_le_of_ne le_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hM.γ_lt_one)))

theorem occ_eq : M.occ = scale M • stateSeries M := rfl

include hM in
theorem occ_prob : IsProbabilityMeasure M.occ := by
  constructor
  rw [occ_eq, Measure.smul_apply, smul_eq_mul, stateSeries_mass M hM]
  exact ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr hM.γ_lt_one)) ENNReal.ofReal_ne_top

include hM in
theorem occ_state_action : M.occ ⊗ₘ M.πe =
    scale M • Measure.sum (fun t => weights M t • stateAction M t) := by
  letI := hM.markov_πe
  letI := stateSeries_finite M hM
  letI (t : ℕ) := stateOnly_prob M hM t
  haveI (t : ℕ) : SFinite (weights M t • stateOnly M t) := by
    letI : IsFiniteMeasure (weights M t • stateOnly M t) := by
      constructor
      rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top
    infer_instance
  rw [occ_eq, Measure.compProd_smul_left, stateSeries, Measure.compProd_sum_left]
  congr 1
  apply congrArg Measure.sum
  funext t
  rw [Measure.compProd_smul_left, ← stateAction_disintegrate M hM]

include hM in
theorem occ_balance : M.occ = scale M • M.ν0e +
    ENNReal.ofReal M.γ • (M.P ∘ₘ (M.occ ⊗ₘ M.πe)) := by
  rw [occ_state_action M hM, Measure.comp_smul, Measure.bind_sum _ _ M.P.aemeasurable, occ_eq]
  simp_rw [Measure.comp_smul, ← stateOnly_succ M hM]
  ext s hs
  simp only [stateSeries, Measure.smul_apply, Measure.add_apply, smul_eq_mul, Measure.sum_apply _ hs]
  have htail : (∑' t, weights M (t+1) * stateOnly M (t+1) s) =
      ENNReal.ofReal M.γ * ∑' t, weights M t * stateOnly M (t+1) s := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro t
    rw [weights_succ M hM]
    ac_rfl
  rw [tsum_eq_zero_add' ENNReal.summable, stateOnly_zero M hM, htail,
    show weights M 0 = 1 by simp [weights], one_mul, mul_add]
  ac_rfl

end OffPolicyDRL.CrossFit.Occupancy
end OccupancyPacket

section ObservationChangePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

/-- Change the first marginal of a composition product, leaving the kernel fixed. -/
theorem density_compProd_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (κ : Kernel X Y) [IsFiniteKernel κ] (d : X → ℝ≥0∞) (hd : Measurable d)
    (heq : ν.withDensity d = μ) : (ν ⊗ₘ κ).withDensity (fun x => d x.1) = μ ⊗ₘ κ := by
  have hac : μ ≪ ν := heq ▸ withDensity_absolutelyContinuous ν d
  have hr : μ.rnDeriv ν =ᵐ[ν] d := heq ▸ Measure.rnDeriv_withDensity ν hd
  have hrprod := Measure.ae_eq_compProd_of_ae_eq_fst κ (by fun_prop) hd hr
  have h := (rnDeriv_measure_compProd_left μ ν κ).trans hrprod
  rw [withDensity_congr_ae h.symm]
  exact Measure.withDensity_rnDeriv_eq _ _ (hac.compProd_left _)

/-- A finite change of measure gives both weighted integrability and the
integral identity, even if the density itself is unbounded. -/
theorem integral_of_density {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [IsFiniteMeasure ν] {d : X → ℝ≥0∞} (hd : Measurable d)
    (hν : μ.withDensity d = ν) {f : X → ℝ} (hf : Integrable f ν) :
    Integrable (fun x => (d x).toReal * f x) μ ∧
      (∫ x, (d x).toReal * f x ∂μ) = ∫ x, f x ∂ν := by
  have hderiv : ν.rnDeriv μ =ᵐ[μ] d := hν ▸ Measure.rnDeriv_withDensity μ hd
  have hdtop : ∀ᵐ x ∂μ, d x < ∞ := by
    filter_upwards [hderiv, Measure.rnDeriv_lt_top ν μ] with x hx ht
    exact hx ▸ ht
  constructor
  · exact (integrable_withDensity_iff_integrable_smul' hd hdtop).mp (hν.symm ▸ hf)
  · rw [← hν, integral_withDensity_eq_integral_toReal_smul hd hdtop]
    simp only [smul_eq_mul]

-- The exact recorded observation marginals from the accepted variance packet.
theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb


variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable (M : Model S A) (hM : M.Standing)

abbrev Observation (S A : Type*) := S × A × ℝ × S
abbrev RawObservation (S A : Type*) := (S × A) × (ℝ × S)

def regroup (x : RawObservation S A) : Observation S A := (x.1.1, x.1.2, x.2.1, x.2.2)

noncomputable def rawBehavior : Measure (RawObservation S A) :=
  (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)

noncomputable def rawEvaluation : Measure (RawObservation S A) :=
  (M.occ ⊗ₘ M.πe) ⊗ₘ (M.Rw ×ₖ M.P)

noncomputable def actionDensity [MeasurableSpace.CountablyGenerated A] (x : S × A) : ℝ≥0∞ :=
  M.occ.rnDeriv M.ν0b x.1 * Kernel.rnDeriv M.πe M.πb x.1 x.2

variable [MeasurableSpace.CountablyGenerated A]

theorem actionDensity_measurable : Measurable (actionDensity M) :=
  ((Measure.measurable_rnDeriv _ _).comp measurable_fst).mul (Kernel.measurable_rnDeriv _ _)

include hM in
theorem weighted_state_action : (M.ν0b ⊗ₘ M.πb).withDensity (actionDensity M) = M.occ ⊗ₘ M.πe := by
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.prob_ν0b
  letI := occ_prob M hM
  let d := Kernel.rnDeriv M.πe M.πb
  have hK : M.πb.withDensity d = M.πe :=
    Kernel.ext fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s)
  haveI : IsMarkovKernel (M.πb.withDensity d) := hK ▸ hM.markov_πe
  have hObs : (M.ν0b ⊗ₘ M.πb).withDensity (fun x => M.occ.rnDeriv M.ν0b x.1) = M.occ ⊗ₘ M.πb :=
    density_compProd_fst M.occ M.ν0b M.πb _ (Measure.measurable_rnDeriv _ _)
      (Measure.withDensity_rnDeriv_eq _ _ hM.visitation_ac)
  unfold actionDensity
  rw [show (fun x : S × A => M.occ.rnDeriv M.ν0b x.1 * d x.1 x.2) =
      ((fun x => M.occ.rnDeriv M.ν0b x.1) * fun x => d x.1 x.2) by rfl,
    withDensity_mul _ (by fun_prop) (Kernel.measurable_rnDeriv _ _), hObs,
    ← Measure.compProd_withDensity (Kernel.measurable_rnDeriv _ _), hK]

include hM in
theorem raw_eval_prob : IsProbabilityMeasure (rawEvaluation M) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawEvaluation
  infer_instance

include hM in
theorem raw_density : (rawBehavior M).withDensity (fun x => actionDensity M x.1) = rawEvaluation M := by
  letI := occ_prob M hM
  letI := hM.prob_ν0b
  letI := hM.markov_πe
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawBehavior rawEvaluation
  exact density_compProd_fst _ _ _ _ (actionDensity_measurable M) (weighted_state_action M hM)

include hM in
theorem integral_weighted_observation {G : Observation S A → ℝ} (hG : Measurable G)
    (hInt : Integrable (G ∘ regroup) (rawEvaluation M)) :
    Integrable (fun o => M.w o.1 * M.η o.1 o.2.1 * G o) M.obsLaw ∧
    (∫ o, M.w o.1 * M.η o.1 o.2.1 * G o ∂M.obsLaw) = ∫ x, G (regroup x) ∂rawEvaluation M := by
  letI := raw_eval_prob M hM
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure (rawBehavior M) := by unfold rawBehavior; infer_instance
  let W : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * G o
  have hD : Measurable (fun x : RawObservation S A => actionDensity M x.1) :=
    (actionDensity_measurable M).comp measurable_fst
  have hm : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  have hW : Measurable W := by
    have hw : Measurable M.w := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    have he : Measurable (fun x : S × A => M.η x.1 x.2) :=
      (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal
    have hsa : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
    exact ((hw.comp measurable_fst).mul (he.comp hsa)).mul hG
  have hcomp : W ∘ regroup = fun x => (actionDensity M x.1).toReal * G (regroup x) := by
    funext x
    simp only [W, Function.comp_apply, regroup, actionDensity, ENNReal.toReal_mul, Model.w, Model.η]
  have h := integral_of_density (rawBehavior M) (rawEvaluation M) hD (raw_density M hM) hInt
  change Integrable W ((rawBehavior M).map regroup) ∧
    (∫ o, W o ∂((rawBehavior M).map regroup)) = _
  refine ⟨(integrable_map_measure hW.aestronglyMeasurable hm.aemeasurable).2 ?_, ?_⟩
  · rw [hcomp]; exact h.1
  · rw [integral_map hm.aemeasurable hW.aestronglyMeasurable]
    change (∫ x, (W ∘ regroup) x ∂rawBehavior M) = _
    rw [hcomp]
    exact h.2

include hM in
theorem integral_weighted_state {f : S → ℝ} (hf : Measurable f) (hInt : Integrable f M.occ) :
    Integrable (fun o : Observation S A => M.w o.1 * f o.1) M.obsLaw ∧
    (∫ o, M.w o.1 * f o.1 ∂M.obsLaw) = ∫ s, f s ∂M.occ := by
  letI := occ_prob M hM
  letI := hM.prob_ν0b
  let F := fun s => M.w s * f s
  have hF : Measurable F := ((Measure.measurable_rnDeriv _ _).ennreal_toReal).mul hf
  have h := integral_of_density M.ν0b M.occ (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _ hM.visitation_ac) hInt
  change Integrable (F ∘ Prod.fst) M.obsLaw ∧ (∫ o, (F ∘ Prod.fst) o ∂M.obsLaw) = _
  constructor
  · apply (integrable_map_measure hF.aestronglyMeasurable measurable_fst.aemeasurable).1
    rw [obs_state M hM]
    exact h.1
  · have hm : Measurable (Prod.fst : Observation S A → S) := measurable_fst
    calc
      _ = ∫ s, F s ∂(M.obsLaw.map Prod.fst) := (integral_map hm.aemeasurable hF.aestronglyMeasurable).symm
      _ = _ := by rw [obs_state M hM]; exact h.2

include hM in
theorem rawEvaluation_next : (rawEvaluation M).map (fun x => x.2.2) = M.P ∘ₘ (M.occ ⊗ₘ M.πe) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  rw [show (rawEvaluation M).map (fun x => x.2.2) = (rawEvaluation M).snd.map Prod.snd by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_snd]; rfl]
  rw [rawEvaluation, Measure.snd_compProd, Measure.map_comp _ _ measurable_snd]
  rw [← Kernel.snd_eq, Kernel.snd_prod]

end OffPolicyDRL.CrossFit.Occupancy
end ObservationChangePacket

section RewardIdentityPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def actionSeries : Measure (S × A) := Measure.sum fun t => weights M t • stateAction M t

include hM in
theorem actionSeries_finite : IsFiniteMeasure (actionSeries M) := by
  have ha (t : ℕ) : stateAction M t Set.univ = 1 := (stateAction_prob M hM t).measure_univ
  have hb (t : ℕ) : stateOnly M t Set.univ = 1 := (stateOnly_prob M hM t).measure_univ
  have he : actionSeries M Set.univ = stateSeries M Set.univ := by
    simp only [actionSeries, stateSeries, Measure.sum_apply _ MeasurableSet.univ,
      Measure.smul_apply, smul_eq_mul, ha, hb]
  constructor
  rw [he]
  exact (stateSeries_finite M hM).measure_univ_lt_top

noncomputable def discountedTerms (t : ℕ) : ℝ :=
  M.γ ^ t * ∫ x, M.meanReward x ∂stateAction M t

include hM in
theorem discountedTerms_summable : Summable (discountedTerms M) := by
  have hbound (t : ℕ) : ‖discountedTerms M t‖ ≤ M.γ ^ t * M.Rmax := by
    letI := stateAction_prob M hM t
    unfold discountedTerms
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))) (pow_nonneg hM.γ_nonneg _)
  exact (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    ((summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax)).of_norm

include hM in
theorem value_series : M.ρ = (1-M.γ) * ∑' t, discountedTerms M t := by
  have hγ := (hasSum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hh := (discountedTerms_summable M hM).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have H := (hγ.inv₀ (inv_ne_zero (sub_ne_zero.mpr hM.γ_lt_one.ne'))).mul hh
  have H' : Tendsto (fun T : ℕ => M.policyValueT M.γ M.ν0e M.πe T) atTop
      (𝓝 ((1 - M.γ) * ∑' t, discountedTerms M t)) := by
    simpa only [Function.comp_apply, inv_inv, MDP.policyValueT, discountedTerms, stateAction] using H
  exact H'.limUnder_eq

private theorem bounded_integrable_finite {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

include hM in
theorem value_occ_integral : M.ρ = ∫ x, M.meanReward x ∂(M.occ ⊗ₘ M.πe) := by
  letI := actionSeries_finite M hM
  have hi : Integrable M.toMDP.meanReward (actionSeries M) :=
    bounded_integrable_finite (mean_measurable M hM) (mean_norm_le M hM)
  rw [value_series M hM, occ_state_action M hM]
  rw [integral_smul_measure, integral_sum_measure hi]
  simp only [scale, ENNReal.toReal_ofReal (sub_nonneg.mpr hM.γ_lt_one.le), smul_eq_mul]
  congr 1
  apply tsum_congr
  intro t
  rw [integral_smul_measure, weights, ENNReal.toReal_ofReal (pow_nonneg hM.γ_nonneg _)]
  rfl

include hM in
theorem raw_reward_integrable : Integrable (fun x : RawObservation S A => x.2.1) (rawEvaluation M) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI := raw_eval_prob M hM
  have hs : ∀ᵐ x : RawObservation S A ∂rawEvaluation M, x.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
    unfold rawEvaluation
    apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
    refine Eventually.of_forall fun x => ?_
    change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
    apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
    change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
    rw [Kernel.fst_prod]
    exact hM.bounded.reward_mem x
  have hm : Measurable (fun x : RawObservation S A => x.2.1) := by fun_prop
  apply (integrable_const M.Rmax).mono' hm.aestronglyMeasurable
  filter_upwards [hs] with x hx
  exact (Real.norm_of_nonneg hx.1).trans_le hx.2

include hM in
theorem raw_reward_eval : (∫ x : RawObservation S A, x.2.1 ∂rawEvaluation M) =
    ∫ y, M.meanReward y ∂(M.occ ⊗ₘ M.πe) := by
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  unfold rawEvaluation
  rw [Measure.integral_compProd (raw_reward_integrable M hM)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change (∫ o : ℝ × S, o.1 ∂(M.Rw ×ₖ M.P) x) = ∫ r, r ∂M.Rw x
  have hmap : ((M.Rw ×ₖ M.P) x).map Prod.fst = M.Rw x := by
    rw [← Kernel.fst_apply, Kernel.fst_prod]
  rw [← hmap]
  exact (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm

include hM in
theorem weighted_reward :
    Integrable (fun o : Observation S A => M.w o.1 * M.η o.1 o.2.1 * o.2.2.1) M.obsLaw ∧
    M.ρ = ∫ o, M.w o.1 * M.η o.1 o.2.1 * o.2.2.1 ∂M.obsLaw := by
  let G : Observation S A → ℝ := fun o => o.2.2.1
  have hG : Measurable G := by unfold G; fun_prop
  have hi : Integrable (G ∘ regroup) (rawEvaluation M) := raw_reward_integrable M hM
  obtain ⟨hI,hEq⟩ := integral_weighted_observation M hM hG hi
  exact ⟨hI, (value_occ_integral M hM).trans ((raw_reward_eval M hM).symm.trans hEq.symm)⟩

end OffPolicyDRL.CrossFit.Occupancy
end RewardIdentityPacket

section BellmanPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def returnTerm (t : ℕ) (x : S × A) : ℝ :=
  M.γ ^ t * ∫ y, M.meanReward y ∂(M.stepKernelPow M.πe t x)

include hM in
theorem returnTerm_meas (k : ℕ) : Measurable (returnTerm M k) := by
  letI := step_markov M hM k
  exact measurable_const.mul ((mean_measurable M hM).stronglyMeasurable.integral_kernel
    (κ := M.stepKernelPow M.πe k)).measurable

include hM in
theorem returnTerm_bound (k : ℕ) (x : S × A) : ‖returnTerm M k x‖ ≤ M.γ ^ k * M.Rmax := by
  letI := step_markov M hM k
  unfold returnTerm
  rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))) (pow_nonneg hM.γ_nonneg _)

include hM in
theorem discounted_return_integral (μ : Measure (S × A)) [IsProbabilityMeasure μ] :
    (∫ x, M.q x ∂μ) = ∑' k, ∫ x, returnTerm M k x ∂μ := by
  change (∫ x, ∑' k, returnTerm M k x ∂μ) = _
  symm
  apply integral_tsum_of_summable_integral_norm
  · intro k
    exact integ_bounded (returnTerm_meas M hM k) (returnTerm_bound M hM k)
  · apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    · intro k
      exact (le_abs_self _).trans (norm_integ_bounded
        (Eventually.of_forall fun x => by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using returnTerm_bound M hM k x))
    · exact (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax

theorem step_pow_right (k : ℕ) :
    M.stepKernelPow M.πe (k+1) = M.stepKernelPow M.πe k ∘ₖ M.stepKernel M.πe := by
  induction k with
  | zero => simp [MDP.stepKernelPow]
  | succ k ih =>
    calc
      _ = M.stepKernel M.πe ∘ₖ M.stepKernelPow M.πe (k+1) := rfl
      _ = M.stepKernel M.πe ∘ₖ (M.stepKernelPow M.πe k ∘ₖ M.stepKernel M.πe) := by rw [ih]
      _ = _ := (Kernel.comp_assoc _ _ _).symm

include hM in
theorem q_bellman_step (x : S × A) :
    M.q x = M.meanReward x + M.γ * ∫ y, M.q y ∂M.stepKernel M.πe x := by
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  letI : IsMarkovKernel (M.stepKernel M.πe) := by unfold MDP.stepKernel; infer_instance
  have hsum : Summable (fun k => returnTerm M k x) :=
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x)
      ((summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax)).of_norm
  let K := M.stepKernel M.πe
  have hzero : returnTerm M 0 x = M.meanReward x := by
    unfold returnTerm
    rw [pow_zero, one_mul, MDP.stepKernelPow, Kernel.id_apply]
    exact integral_dirac' _ _ (mean_measurable M hM).stronglyMeasurable
  have htail (k : ℕ) :
      returnTerm M (k+1) x = M.γ * (∫ y, returnTerm M k y ∂K x) := by
    letI := step_markov M hM (k+1)
    letI := step_markov M hM k
    let κ := M.stepKernelPow M.πe k
    have heq : M.stepKernelPow M.πe (k+1) = κ ∘ₖ K := step_pow_right M k
    have hi : Integrable M.toMDP.meanReward (M.stepKernelPow M.πe (k+1) x) :=
      integ_bounded (mean_measurable M hM) (mean_norm_le M hM)
    rw [heq] at hi
    have hc : (∫ z, M.meanReward z ∂((κ ∘ₖ K) x)) =
        ∫ y, (∫ z, M.meanReward z ∂κ y) ∂K x :=
      Kernel.integral_comp hi
    have hs : (∫ y, returnTerm M k y ∂K x) =
        M.γ ^ k * (∫ y, (∫ z, M.meanReward z ∂κ y) ∂K x) :=
      integral_const_mul (M.γ ^ k) _
    change M.γ ^ (k+1) * (∫ z, M.meanReward z ∂(M.stepKernelPow M.πe (k+1) x)) = _
    rw [heq, hc, hs, pow_succ]
    ring
  calc
    M.q x = returnTerm M 0 x + ∑' k, returnTerm M (k+1) x := tsum_eq_zero_add' ((summable_nat_add_iff 1).mpr hsum)
    _ = M.meanReward x + ∑' k, M.γ * (∫ y, returnTerm M k y ∂K x) := by
      simp only [hzero, htail]
    _ = _ := by rw [tsum_mul_left, ← discounted_return_integral M hM (K x)]


include hM in
theorem initial_value_formula : (1-M.γ) * (∫ s, M.v s ∂M.ν0e) = M.ρ := by
  letI := hM.markov_πe
  letI := hM.prob_ν0e
  let μ := M.ν0e ⊗ₘ M.πe
  have hmeas : Measurable M.q := by
    change Measurable (fun x => ∑' k, returnTerm M k x)
    exact Measurable.tsum (returnTerm_meas M hM)
  have hbound : ∀ x, ‖M.q x‖ ≤ ∑' k : ℕ, M.γ^k * M.Rmax := by
    intro x
    change ‖∑' k, returnTerm M k x‖ ≤ _
    have h := (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x) h
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => returnTerm_bound M hM k x) h)
  have hq : Integrable M.q μ := integ_bounded hmeas hbound
  have he : (∫ x, M.q x ∂μ) = ∫ s, M.v s ∂M.ν0e := Measure.integral_compProd hq
  rw [← he, discounted_return_integral M hM μ, value_series M hM]
  congr 1
  apply tsum_congr
  intro k
  unfold returnTerm discountedTerms
  rw [integral_const_mul]
  congr 1
  letI := step_markov M hM k
  letI := stateAction_prob M hM k
  have hi : Integrable M.toMDP.meanReward (stateAction M k) :=
    integ_bounded (mean_measurable M hM) (mean_norm_le M hM)
  have heq : stateAction M k = (M.stepKernelPow M.πe k ∘ₖ Kernel.const Unit μ) () :=
    Measure.comp_eq_comp_const_apply
  rw [heq] at hi ⊢
  exact (Kernel.integral_comp hi).symm

end OffPolicyDRL.CrossFit.Occupancy
end BellmanPacket

section BiasCorePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

noncomputable def returnBound : ℝ := ∑' k : ℕ, M.γ ^ k * M.Rmax

include hM in
theorem q_bounds : Measurable M.q ∧ ∀ x, ‖M.q x‖ ≤ returnBound M := by
  refine ⟨Measurable.tsum (returnTerm_meas M hM), ?_⟩
  intro x
  change ‖∑' k, returnTerm M k x‖ ≤ returnBound M
  have h := (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => returnTerm_bound M hM k x) h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun k => returnTerm_bound M hM k x) h)

include hM in
theorem v_bounds : Measurable M.v ∧ ∀ s, ‖M.v s‖ ≤ returnBound M := by
  letI := hM.markov_πe
  have hq := q_bounds M hM
  refine ⟨hq.1.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe) |>.measurable, ?_⟩
  intro s
  change ‖∫ a, M.q (s, a) ∂M.πe s‖ ≤ returnBound M
  exact norm_integ_bounded (Eventually.of_forall fun a => hq.2 (s, a))

include hM in
theorem step_expectation (x : S × A) :
    (∫ y, M.q y ∂M.stepKernel M.πe x) = ∫ s, M.v s ∂M.P x := by
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  let K : Kernel S (S × A) := Kernel.id ×ₖ M.πe
  have hq := q_bounds M hM
  have hI : Integrable M.q ((K ∘ₖ M.P) x) := integ_bounded hq.1 hq.2
  change (∫ y, M.q y ∂(K ∘ₖ M.P) x) = _
  rw [Kernel.integral_comp hI]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change (∫ y : S × A, M.q y ∂(Kernel.id ×ₖ M.πe) s) = M.v s
  rw [Kernel.prod_apply, Kernel.id_apply]
  have hi : Integrable M.q ((Measure.dirac s).prod (M.πe s)) := integ_bounded hq.1 hq.2
  rw [integral_prod M.q hi]
  exact integral_dirac' _ _
    (hq.1.stronglyMeasurable.integral_prod_right' (ν := M.πe s))

noncomputable def bellmanResidual (x : S × A) (z : ℝ × S) : ℝ :=
  z.1 + M.γ * M.v z.2 - M.q x

include hM in
theorem reward_range_on_row (x : S × A) :
    ∀ᵐ z : ℝ × S ∂(M.Rw ×ₖ M.P) x, z.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

include hM in
theorem reward_integrable_on_row (x : S × A) :
    Integrable (Prod.fst : ℝ × S → ℝ) ((M.Rw ×ₖ M.P) x) := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  apply (integrable_const M.Rmax).mono' measurable_fst.aestronglyMeasurable
  filter_upwards [reward_range_on_row M hM x] with z hz
  exact (Real.norm_of_nonneg hz.1).trans_le hz.2

include hM in
theorem bellman_residual_zero (x : S × A) :
    (∫ z, bellmanResidual M x z ∂(M.Rw ×ₖ M.P) x) = 0 := by
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  let μ := (M.Rw ×ₖ M.P) x
  have hR : Integrable (Prod.fst : ℝ × S → ℝ) μ := reward_integrable_on_row M hM x
  have hvb := v_bounds M hM
  have hV : Integrable (fun z : ℝ × S => M.v z.2) μ :=
    integ_bounded (hvb.1.comp measurable_snd) (fun z => hvb.2 z.2)
  have hmapR : μ.map Prod.fst = M.Rw x := by
    rw [← Kernel.fst_apply, Kernel.fst_prod]
  have hmapV : μ.map Prod.snd = M.P x := by
    rw [← Kernel.snd_apply, Kernel.snd_prod]
  have hmean : (∫ z : ℝ × S, z.1 ∂μ) = M.meanReward x := by
    conv_rhs => change (∫ r, r ∂M.Rw x); rw [← hmapR]
    exact (integral_map measurable_fst.aemeasurable measurable_id.aestronglyMeasurable).symm
  have hnext : (∫ z : ℝ × S, M.v z.2 ∂μ) = ∫ s, M.v s ∂M.P x := by
    conv_rhs => rw [← hmapV]
    exact (integral_map measurable_snd.aemeasurable hvb.1.aestronglyMeasurable).symm
  have hconst : (∫ _ : ℝ × S, M.q x ∂μ) = M.q x := by simp [measureReal_def]
  have hb := q_bellman_step M hM x
  rw [step_expectation M hM] at hb
  change (∫ z : ℝ × S, z.1 + M.γ * M.v z.2 - M.q x ∂μ) = 0
  have hsum : Integrable (fun z : ℝ × S => z.1 + M.γ * M.v z.2) μ :=
    hR.add (hV.const_mul M.γ)
  rw [integral_sub hsum (integrable_const (M.q x)),
    integral_add hR (hV.const_mul M.γ), integral_const_mul, hmean, hnext, hconst]
  exact sub_eq_zero.mpr hb.symm

/-- Keep the observation-state law and change only the action policy. -/
noncomputable def rawActionPolicy : Measure (RawObservation S A) :=
  (M.ν0b ⊗ₘ M.πe) ⊗ₘ (M.Rw ×ₖ M.P)

include hM in
theorem action_only_change (G : Observation S A → ℝ) (hG : Measurable G)
    (hInt : Integrable (G ∘ regroup) (rawActionPolicy M)) :
    Integrable (fun o => M.η o.1 o.2.1 * G o) M.obsLaw ∧
      (∫ o, M.η o.1 o.2.1 * G o ∂M.obsLaw) =
        ∫ x, (G ∘ regroup) x ∂rawActionPolicy M := by
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure (rawBehavior M) := by unfold rawBehavior; infer_instance
  letI : IsProbabilityMeasure (rawActionPolicy M) := by unfold rawActionPolicy; infer_instance
  let d := Kernel.rnDeriv M.πe M.πb
  have hd : Measurable (fun x : S × A => d x.1 x.2) := Kernel.measurable_rnDeriv _ _
  have hpol : M.πb.withDensity d = M.πe :=
    Kernel.ext fun s => Kernel.withDensity_rnDeriv_eq (hM.policy_ac s)
  have hSA : (M.ν0b ⊗ₘ M.πb).withDensity (fun x => d x.1 x.2) = M.ν0b ⊗ₘ M.πe := by
    rw [← Measure.compProd_withDensity hd, hpol]
  have hraw : (rawBehavior M).withDensity (fun x => d x.1.1 x.1.2) = rawActionPolicy M := by
    unfold rawBehavior rawActionPolicy
    exact density_compProd_fst (M.ν0b ⊗ₘ M.πe) (M.ν0b ⊗ₘ M.πb)
      (M.Rw ×ₖ M.P) (fun x : S × A => d x.1 x.2) hd hSA
  have hreg : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  let F : Observation S A → ℝ := fun o => M.η o.1 o.2.1 * G o
  have hsa : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
  have hF : Measurable F := (hd.ennreal_toReal.comp hsa).mul hG
  have hf : F ∘ regroup = fun x => (d x.1.1 x.1.2).toReal * (G ∘ regroup) x := rfl
  obtain ⟨hi, he⟩ := integral_of_density (rawBehavior M) (rawActionPolicy M)
    (hd.comp (measurable_fst : Measurable (Prod.fst : RawObservation S A → S × A))) hraw hInt
  change Integrable F ((rawBehavior M).map regroup) ∧
    (∫ o, F o ∂(rawBehavior M).map regroup) = _
  refine ⟨(integrable_map_measure hF.aestronglyMeasurable hreg.aemeasurable).2 ?_, ?_⟩
  · rw [hf]; exact hi
  · rw [integral_map hreg.aemeasurable hF.aestronglyMeasurable]
    change (∫ x, (F ∘ regroup) x ∂rawBehavior M) = _
    rw [hf]
    exact he

include hM in
theorem true_q_score (w' : S → ℝ) (hw : Measurable w')
    (hwb : ∃ C : ℝ, ∀ s, |w' s| ≤ C) :
    (∫ o, M.ψ w' M.q o ∂M.obsLaw) = (1 - M.γ) * (∫ s, M.v s ∂M.ν0e) := by
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.obsLaw := by
    unfold Model.obsLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  letI : IsProbabilityMeasure (rawActionPolicy M) := by unfold rawActionPolicy; infer_instance
  obtain ⟨C, hC⟩ := hwb
  have hqb := q_bounds M hM
  have hvb := v_bounds M hM
  let G : Observation S A → ℝ := fun o => w' o.1 * bellmanResidual M (o.1, o.2.1) (o.2.2.1, o.2.2.2)
  have hmSA : Measurable (fun o : Observation S A => (o.1, o.2.1)) := by fun_prop
  have hmR : Measurable (fun o : Observation S A => o.2.2.1) := by fun_prop
  have hmS : Measurable (fun o : Observation S A => o.2.2.2) := by fun_prop
  have hG : Measurable G := (hw.comp measurable_fst).mul
    ((hmR.add (measurable_const.mul (hvb.1.comp hmS))).sub (hqb.1.comp hmSA))
  have hreg : Measurable (regroup : RawObservation S A → Observation S A) := by unfold regroup; fun_prop
  have reward_ae : ∀ᵐ x : RawObservation S A ∂rawActionPolicy M, x.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
    unfold rawActionPolicy
    exact (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
      (Eventually.of_forall (reward_range_on_row M hM))
  have hi : Integrable (G ∘ regroup) (rawActionPolicy M) := by
    apply (integrable_const (|C| * (M.Rmax + ‖M.γ‖ * returnBound M + returnBound M))).mono'
      (hG.comp hreg).aestronglyMeasurable
    filter_upwards [reward_ae] with x hr
    change ‖w' x.1.1 * bellmanResidual M x.1 x.2‖ ≤ _
    rw [norm_mul]
    refine mul_le_mul ((hC x.1.1).trans (le_abs_self C)) ?_ (norm_nonneg _) (abs_nonneg C)
    unfold bellmanResidual
    calc
      _ ≤ ‖x.2.1 + M.γ * M.v x.2.2‖ + ‖M.q x.1‖ := norm_sub_le _ _
      _ ≤ (‖x.2.1‖ + ‖M.γ * M.v x.2.2‖) + ‖M.q x.1‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [Real.norm_of_nonneg hr.1, norm_mul]
        exact add_le_add (add_le_add hr.2 (mul_le_mul_of_nonneg_left (hvb.2 _) (norm_nonneg _))) (hqb.2 _)
  have hexpect : (∫ x, (G ∘ regroup) x ∂rawActionPolicy M) = 0 := by
    have hf := Measure.integral_compProd hi
    change (∫ x, (G ∘ regroup) x ∂rawActionPolicy M) = _ at hf
    rw [hf]
    calc
      _ = ∫ _ : S × A, (0 : ℝ) ∂(M.ν0b ⊗ₘ M.πe) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change (∫ z, w' x.1 * bellmanResidual M x z ∂(M.Rw ×ₖ M.P) x) = 0
        rw [integral_const_mul, bellman_residual_zero M hM x, mul_zero]
      _ = _ := integral_zero _ _
  obtain ⟨hW, hEq⟩ := action_only_change M hM G hG hi
  let I := (1 - M.γ) * (∫ s, M.v s ∂M.ν0e)
  have hsplit : M.ψ w' M.q = fun o => I + M.η o.1 o.2.1 * G o := by
    funext o
    unfold Model.ψ G I bellmanResidual
    have hv : M.vOf' M.q = M.v := rfl
    rw [hv]
    ring
  rw [hsplit, integral_add (integrable_const I) hW, hEq, hexpect, add_zero]
  simp [I, measureReal_def]

end OffPolicyDRL.CrossFit.Occupancy
end BiasCorePacket

section BalanceMomentPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

include hM in
theorem integral_weighted_next {f : S → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ s, ‖f s‖ ≤ B) :
    Integrable (fun o : Observation S A => M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2) M.obsLaw ∧
    (∫ o, M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2 ∂M.obsLaw) =
      ∫ s, f s ∂(M.P ∘ₘ (M.occ ⊗ₘ M.πe)) := by
  letI := raw_eval_prob M hM
  let G : Observation S A → ℝ := fun o => f o.2.2.2
  have hG : Measurable G := hf.comp (by fun_prop)
  have hmf : Measurable (fun x : RawObservation S A => f x.2.2) := hf.comp (by fun_prop)
  have hInt : Integrable (G ∘ regroup) (rawEvaluation M) :=
    integ_bounded hmf fun x => hb x.2.2
  obtain ⟨h₁, h₂⟩ := integral_weighted_observation M hM hG hInt
  refine ⟨h₁, h₂.trans ?_⟩
  change (∫ x, f x.2.2 ∂rawEvaluation M) = _
  rw [← integral_map (by fun_prop : Measurable (fun x : RawObservation S A => x.2.2)).aemeasurable
    hf.aestronglyMeasurable, rawEvaluation_next M hM]

omit [MeasurableSpace.CountablyGenerated A] in
include hM in
theorem occ_integral_balance {f : S → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ s, ‖f s‖ ≤ B) :
    (∫ s, f s ∂M.occ) = (1-M.γ) * (∫ s, f s ∂M.ν0e) +
      M.γ * (∫ s, f s ∂(M.P ∘ₘ (M.occ ⊗ₘ M.πe))) := by
  letI := hM.prob_ν0e
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_P
  have h0 := (integ_bounded (μ := M.ν0e) hf hb).smul_measure (c := scale M) ENNReal.ofReal_ne_top
  have h1 := (integ_bounded (μ := M.P ∘ₘ (M.occ ⊗ₘ M.πe)) hf hb).smul_measure
    (c := ENNReal.ofReal M.γ) ENNReal.ofReal_ne_top
  have he := congrArg (fun μ : Measure S => ∫ s, f s ∂μ) (occ_balance M hM)
  rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure] at he
  simpa [scale, smul_eq_mul, ENNReal.toReal_ofReal hM.γ_nonneg,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hM.γ_lt_one.le)] using he

include hM in
theorem discounted_moment (f : S → ℝ) (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, |f s| ≤ C) :
    M.Lfun M.w f = 0 := by
  obtain ⟨C, hC⟩ := hfb
  have hb : ∀ s, ‖f s‖ ≤ C := fun s => by simpa only [Real.norm_eq_abs] using hC s
  letI := occ_prob M hM
  have hnext := integral_weighted_next M hM hf hb
  have hstate := integral_weighted_state M hM hf (integ_bounded hf hb)
  have hsplit : (∫ o, (M.γ * M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2 - M.w o.1 * f o.1) ∂M.obsLaw) =
      M.γ * (∫ o, M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2 ∂M.obsLaw) -
      (∫ o, M.w o.1 * f o.1 ∂M.obsLaw) := by
    rw [← integral_const_mul]
    calc
      _ = ∫ o, (M.γ * (M.w o.1 * M.η o.1 o.2.1 * f o.2.2.2) - M.w o.1 * f o.1) ∂M.obsLaw :=
        integral_congr_ae (Eventually.of_forall fun _ => by ring)
      _ = _ := integral_sub (hnext.1.const_mul M.γ) hstate.1
  rw [Model.Lfun, hsplit, hnext.2, hstate.2, occ_integral_balance M hM hf hb]
  ring

end OffPolicyDRL.CrossFit.Occupancy
end BalanceMomentPacket

section WeightScorePacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

include hM in
theorem eval_bounded {q' : S × A → ℝ} {C : ℝ} (hq : Measurable q') (hb : ∀ x, ‖q' x‖ ≤ C) :
    Measurable (M.vOf' q') ∧ ∀ s, ‖M.vOf' q' s‖ ≤ C := by
  letI := hM.markov_πe
  refine ⟨(hq.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable, ?_⟩
  intro s
  change ‖∫ a, q' (s,a) ∂M.πe s‖ ≤ C
  exact norm_integ_bounded (Eventually.of_forall fun a => hb (s,a))

include hM in
theorem integral_weighted_q {q' : S × A → ℝ} {C : ℝ} (hq : Measurable q') (hb : ∀ x, ‖q' x‖ ≤ C) :
    Integrable (fun o : Observation S A => M.w o.1 * M.η o.1 o.2.1 * q' (o.1,o.2.1)) M.obsLaw ∧
    (∫ o, M.w o.1 * M.η o.1 o.2.1 * q' (o.1,o.2.1) ∂M.obsLaw) =
      ∫ s, M.vOf' q' s ∂M.occ := by
  letI := raw_eval_prob M hM
  letI := occ_prob M hM
  letI := hM.markov_πe
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  let G : Observation S A → ℝ := fun o => q' (o.1,o.2.1)
  have hm : Measurable (fun o : Observation S A => (o.1,o.2.1)) := by fun_prop
  have hG : Measurable G := hq.comp hm
  have hi : Integrable (G ∘ regroup) (rawEvaluation M) :=
    integ_bounded (hq.comp (measurable_fst : Measurable (Prod.fst : RawObservation S A → S × A)))
      (fun x => hb x.1)
  obtain ⟨h1,h2⟩ := integral_weighted_observation M hM hG hi
  refine ⟨h1, h2.trans ?_⟩
  have mapfst : (rawEvaluation M).map Prod.fst = M.occ ⊗ₘ M.πe := by
    exact Measure.fst_compProd (M.occ ⊗ₘ M.πe) (M.Rw ×ₖ M.P)
  have hF : Measurable (Prod.fst : RawObservation S A → S × A) := measurable_fst
  calc
    _ = ∫ x, q' x ∂((rawEvaluation M).map Prod.fst) :=
      (integral_map hF.aemeasurable hq.aestronglyMeasurable).symm
    _ = _ := by
      rw [mapfst, Measure.integral_compProd (integ_bounded hq hb)]
      rfl

include hM in
theorem right_weight_score (q' : S × A → ℝ) (hq' : Measurable q')
    (hq'b : ∃ C : ℝ, ∀ x, |q' x| ≤ C) : ∫ o, M.ψ M.w q' o ∂M.obsLaw = M.ρ := by
  obtain ⟨C,hC⟩ := hq'b
  have hb : ∀ x, ‖q' x‖ ≤ C := fun x => by simpa only [Real.norm_eq_abs] using hC x
  letI := hM.prob_ν0b
  letI := hM.markov_πb
  letI := hM.bounded.markov_Rw
  letI := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.obsLaw := by
    unfold Model.obsLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  let F := M.vOf' q'
  obtain ⟨hF,hFb⟩ := eval_bounded M hM hq' hb
  have hnext := integral_weighted_next M hM hF hFb
  have hq := integral_weighted_q M hM hq' hb
  have hr := weighted_reward M hM
  let I := (1-M.γ) * ∫ s, F s ∂M.ν0e
  let R : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * o.2.2.1
  let V : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * F o.2.2.2
  let Q : Observation S A → ℝ := fun o => M.w o.1 * M.η o.1 o.2.1 * q' (o.1,o.2.1)
  have hbalance := occ_integral_balance M hM hF hFb
  calc
    _ = ∫ o, I + (R o + M.γ * V o - Q o) ∂M.obsLaw :=
      integral_congr_ae (Eventually.of_forall fun o => by unfold Model.ψ I R V Q F; ring)
    _ = I + ((∫ o, R o ∂M.obsLaw) + M.γ * (∫ o, V o ∂M.obsLaw) - (∫ o, Q o ∂M.obsLaw)) := by
      have hR : Integrable R M.obsLaw := hr.1
      have hV : Integrable (fun o => M.γ * V o) M.obsLaw := hnext.1.const_mul M.γ
      have hQ : Integrable Q M.obsLaw := hq.1
      have ha := integral_add (integrable_const (μ := M.obsLaw) I) ((hR.add hV).sub hQ)
      have hs := integral_sub' (hR.add hV) hQ
      have ht := integral_add' hR hV
      change (∫ o, I + (R o + M.γ * V o - Q o) ∂M.obsLaw) = _ at ha
      have hScale : (∫ o, M.γ * V o ∂M.obsLaw) = M.γ * (∫ o, V o ∂M.obsLaw) :=
        integral_const_mul M.γ V
      have hInit : (∫ _ : Observation S A, I ∂M.obsLaw) = I := by
        simp [measureReal_def]
      rw [ha, hs, ht, hInit, hScale]
    _ = _ := by
      unfold I R V Q
      rw [← hr.2, hnext.2, hq.2, hbalance]
      ring

end OffPolicyDRL.CrossFit.Occupancy
end WeightScorePacket

section VarianceSupportPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.MixedBiasSupport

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

theorem accepted_jensen {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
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

private theorem q_interval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (x : S × A) :
    0 ≤ M.q x ∧ M.q x ≤ M.Rmax / (1 - M.γ) := by
  let K (k : ℕ) := M.toMDP.stepKernelPow M.πe k
  let F (k : ℕ) := M.γ ^ k * ∫ y, M.toMDP.meanReward y ∂K k x
  let B (k : ℕ) := M.γ ^ k * M.Rmax
  have hmean (y : S × A) : 0 ≤ M.toMDP.meanReward y := by
    apply integral_nonneg_of_ae
    have hr : ∀ᵐ r ∂M.Rw y, r ∈ Set.Icc (0 : ℝ) M.Rmax := hM.bounded.reward_mem y
    exact hr.mono fun _ h => h.1
  have hF (k : ℕ) : ‖F k‖ ≤ B k := by
    letI : IsMarkovKernel (K k) := step_markov M hM k
    have hm : ‖∫ y, M.toMDP.meanReward y ∂K k x‖ ≤ M.Rmax :=
      norm_integ_bounded (Eventually.of_forall (mean_norm_le M hM))
    dsimp only [F, B]
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg hM.γ_nonneg _)]
    exact mul_le_mul_of_nonneg_left hm (pow_nonneg hM.γ_nonneg _)
  have hB : Summable B :=
    (summable_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one).mul_right M.Rmax
  have hsum : Summable (fun k => ‖F k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hF hB
  have hlim : ∑' k, B k = M.Rmax / (1 - M.γ) := by
    dsimp only [B]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hM.γ_nonneg hM.γ_lt_one, div_eq_mul_inv, mul_comm]
  change 0 ≤ (∑' k, F k) ∧ (∑' k, F k) ≤ _
  constructor
  · apply tsum_nonneg
    exact fun k => mul_nonneg (pow_nonneg hM.γ_nonneg _) (integral_nonneg hmean)
  · rw [← hlim]
    exact (le_abs_self _).trans <|
      (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hF hB)

private theorem eval_values {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) (q' : S × A → ℝ) (hq' : Measurable q')
    {B : ℝ} (hB : ∀ x, 0 ≤ q' x ∧ q' x ≤ B) :
    Measurable (M.vOf' q') ∧ ∀ s, 0 ≤ M.vOf' q' s ∧ M.vOf' q' s ≤ B := by
  letI : IsMarkovKernel M.πe := hM.markov_πe
  refine ⟨(hq'.stronglyMeasurable.integral_kernel_prod_right' (κ := M.πe)).measurable, ?_⟩
  intro s
  change 0 ≤ (∫ a, q' (s,a) ∂M.πe s) ∧ (∫ a, q' (s,a) ∂M.πe s) ≤ B
  refine ⟨integral_nonneg (fun a => (hB (s,a)).1), ?_⟩
  have hnorm : ∀ a, ‖q' (s,a)‖ ≤ B := fun a =>
    by simpa [Real.norm_of_nonneg (hB (s,a)).1] using (hB (s,a)).2
  exact (le_abs_self _).trans (norm_integ_bounded (Eventually.of_forall hnorm))

private theorem obs_state_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    M.obsLaw.map (fun o => (o.1, o.2.1)) = M.ν0b ⊗ₘ M.πb := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd (M.ν0b ⊗ₘ M.πb) (M.Rw ×ₖ M.P)

private theorem obs_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : M.obsLaw.map Prod.fst = M.ν0b := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  calc
    M.obsLaw.map Prod.fst =
        (M.obsLaw.map (fun o => (o.1, o.2.1))).map Prod.fst := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = M.ν0b := by
      rw [obs_state_action M hM]
      exact Measure.fst_compProd M.ν0b M.πb

theorem obs_prob {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) : IsProbabilityMeasure M.obsLaw := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  unfold Model.obsLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem obs_reward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (hM : M.Standing) :
    ∀ᵐ o ∂M.obsLaw, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax := by
  letI : IsMarkovKernel M.πb := hM.markov_πb
  letI : IsMarkovKernel M.Rw := hM.bounded.markov_Rw
  letI : IsMarkovKernel M.P := hM.bounded.markov_P
  letI : IsProbabilityMeasure M.ν0b := hM.prob_ν0b
  let μ : Measure ((S × A) × ℝ × S) := (M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P)
  let pack (p : (S × A) × ℝ × S) : S × A × ℝ × S := (p.1.1, p.1.2, p.2.1, p.2.2)
  have hp : Measurable pack := by dsimp only [pack]; fun_prop
  change ∀ᵐ o ∂μ.map pack, o.2.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff hp.aemeasurable (measurableSet_Icc.preimage (by fun_prop))).2
  change ∀ᵐ p ∂(M.ν0b ⊗ₘ M.πb) ⊗ₘ (M.Rw ×ₖ M.P), p.2.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (Measure.ae_compProd_iff (measurableSet_Icc.preimage (by fun_prop))).2
  refine Eventually.of_forall fun x => ?_
  change ∀ᵐ b : ℝ × S ∂(M.Rw ×ₖ M.P) x, b.1 ∈ Set.Icc (0 : ℝ) M.Rmax
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_Icc).1
  change ∀ᵐ r ∂(M.Rw ×ₖ M.P).fst x, r ∈ Set.Icc (0 : ℝ) M.Rmax
  rw [Kernel.fst_prod]
  exact hM.bounded.reward_mem x

theorem square_add_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, (f x + g x) ^ 2 ∂μ) ≤
      (√(∫ x, f x ^ 2 ∂μ) + √(∫ x, g x ^ 2 ∂μ)) ^ 2 := by
  have hf₂ : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hg₂ : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div _
  have hcross : (∫ x, f x * g x ∂μ) ≤
      √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    have hp : Integrable (fun x => ‖f x‖ * ‖g x‖) μ := hf.norm.integrable_mul hg.norm
    refine (integral_mono hfg hp
      (fun x => by rw [← norm_mul, Real.norm_eq_abs]; exact le_abs_self _)).trans ?_
    simpa [Real.sqrt_eq_rpow, hhalf, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hholder
  have hf_nonneg : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hg_nonneg : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have hex : (fun x => (f x + g x) ^ 2) = fun x => f x ^ 2 + 2 * (f x * g x) + g x ^ 2 := by
    funext x
    ring
  have hmul : Integrable (fun x => 2 * (f x * g x)) μ := hfg.const_mul 2
  have hpart : Integrable (fun x => f x ^ 2 + 2 * (f x * g x)) μ := hf₂.add hmul
  rw [hex, integral_add hpart hg₂, integral_add hf₂ hmul,
    integral_const_mul, add_sq, Real.sq_sqrt hf_nonneg, Real.sq_sqrt hg_nonneg]
  linarith

theorem square_domination {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hg : Integrable (fun x => g x ^ 2) μ)
    {c : ℝ} (hc : 0 ≤ c) (hp : ∀ᵐ x ∂μ, ‖f x‖ ≤ c * ‖g x‖) :
    Integrable (fun x => f x ^ 2) μ ∧
      (∫ x, f x ^ 2 ∂μ) ≤ c ^ 2 * (∫ x, g x ^ 2 ∂μ) := by
  have hpow : ∀ᵐ x ∂μ, f x ^ 2 ≤ c ^ 2 * g x ^ 2 := by
    filter_upwards [hp] with x hx
    have hh := pow_le_pow_left₀ (norm_nonneg (f x)) hx 2
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using hh
  have hright : Integrable (fun x => c ^ 2 * g x ^ 2) μ := hg.const_mul _
  have hleft : Integrable (fun x => f x ^ 2) μ := by
    refine hright.mono' (hf.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hpow] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hi := integral_mono_ae hleft hright hpow
  rw [integral_const_mul] at hi
  exact ⟨hleft, hi⟩

end OffPolicyDRL.CrossFit.MixedBiasSupport
end VarianceSupportPacket

section MixedBiasPacket
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace OffPolicyDRL.CrossFit.Occupancy

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
variable [MeasurableSpace.CountablyGenerated A]
variable (M : Model S A) (hM : M.Standing)

def stateActionOf (o : Observation S A) : S × A := (o.1, o.2.1)

theorem measurable_stateActionOf : Measurable (stateActionOf : Observation S A → S × A) := by
  unfold stateActionOf
  fun_prop

include hM in
theorem eta_obs_le (Cη : ℝ)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη) :
    ∀ᵐ o ∂M.obsLaw, M.η o.1 o.2.1 ≤ Cη := by
  have hs : (M.obsLaw.map stateActionOf) = M.ν0b ⊗ₘ M.πb := obs_state_action M hM
  exact ae_of_ae_map measurable_stateActionOf.aemeasurable (hs.symm ▸ hη)

theorem eta_obs_measurable :
    Measurable (fun o : Observation S A => M.η o.1 o.2.1) :=
  (Kernel.measurable_rnDeriv M.πe M.πb).ennreal_toReal.comp measurable_stateActionOf

include hM in
theorem score_integrable {w' : S → ℝ} {q' : S × A → ℝ} {C D Cη : ℝ}
    (hw : Measurable w') (hq : Measurable q') (hC : 0 ≤ C)
    (hwB : ∀ᵐ o : Observation S A ∂M.obsLaw, ‖w' o.1‖ ≤ C)
    (hqB : ∀ x, ‖q' x‖ ≤ D) (hη : ∀ᵐ o ∂M.obsLaw, M.η o.1 o.2.1 ≤ Cη) :
    Integrable (M.ψ w' q') M.obsLaw := by
  letI := MixedBiasSupport.obs_prob M hM
  obtain ⟨hv, hvB⟩ := eval_bounded M hM hq hqB
  let I := (1 - M.γ) * ∫ s, M.vOf' q' s ∂M.ν0e
  let T (o : Observation S A) := o.2.2.1 + M.γ * M.vOf' q' o.2.2.2 - q' (stateActionOf o)
  let F (o : Observation S A) := w' o.1 * M.η o.1 o.2.1 * T o
  have hR : Measurable (fun o : Observation S A => o.2.2.1) := by fun_prop
  have hn : Measurable (fun o : Observation S A => o.2.2.2) := by fun_prop
  have hTm : Measurable T :=
    (hR.add (measurable_const.mul (hv.comp hn))).sub (hq.comp measurable_stateActionOf)
  have hF : Measurable F := ((hw.comp measurable_fst).mul (eta_obs_measurable M)).mul hTm
  have hFi : Integrable F M.obsLaw := by
    refine (integrable_const (C * Cη * (M.Rmax + ‖M.γ‖ * D + D))).mono' hF.aestronglyMeasurable ?_
    filter_upwards [hη, hwB, MixedBiasSupport.obs_reward M hM] with o he hwO hr
    have hE : 0 ≤ M.η o.1 o.2.1 := ENNReal.toReal_nonneg
    have hvn : ‖M.γ * M.vOf' q' o.2.2.2‖ ≤ ‖M.γ‖ * D := by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hvB _) (norm_nonneg _)
    have hT : ‖T o‖ ≤ M.Rmax + ‖M.γ‖ * D + D := by
      unfold T
      refine (norm_sub_le _ _).trans (add_le_add ?_ (hqB _))
      refine (norm_add_le _ _).trans (add_le_add ?_ hvn)
      rw [Real.norm_of_nonneg hr.1]
      exact hr.2
    unfold F
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hE]
    exact mul_le_mul (mul_le_mul hwO he hE hC) hT (norm_nonneg _)
      (mul_nonneg hC (hE.trans he))
  exact (integrable_const I).add hFi

theorem abs_integral_mul_le_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate (2 : ℝ) 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hH := integral_mul_norm_le_Lp_mul_Lq hconj
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div _
  have hi : |∫ x, f x * g x ∂μ| ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    simpa only [Real.norm_eq_abs, abs_mul] using
      (norm_integral_le_integral_norm (μ := μ) (f := fun x => f x * g x))
  exact hi.trans (by simpa [Real.sqrt_eq_rpow, hhalf, Real.rpow_two, Real.norm_eq_abs, sq_abs] using hH)

include hM in
theorem mixed_bias_bound
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hw : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (wh : S → ℝ) (hwh : Measurable wh) (hwhb : ∀ s, 0 ≤ wh s ∧ wh s ≤ Cw)
    (qh : S × A → ℝ) (hqh : Measurable qh)
    (hqhb : ∀ x, 0 ≤ qh x ∧ qh x ≤ M.Rmax / (1 - M.γ)) :
    |∫ o, M.ψ wh qh o ∂M.obsLaw - M.ρ| ≤
      (Cη + M.γ * Cη * √(CS' * Cη)) * M.normS (fun s => wh s - M.w s) *
        M.normSA (fun x => qh x - M.q x) := by
  letI := MixedBiasSupport.obs_prob M hM
  let O := Observation S A
  let B := M.Rmax / (1 - M.γ)
  let dw (s : S) := wh s - M.w s
  let dq (x : S × A) := qh x - M.q x
  let W (o : O) := dw o.1
  let U (o : O) := W o * M.η o.1 o.2.1
  let Q (o : O) := -(dq (stateActionOf o))
  let V (o : O) := M.vOf' qh o.2.2.2 - M.v o.2.2.2
  let Z (o : O) := Q o + M.γ * V o
  let sqInt (f : O → ℝ) := ∫ o, f o ^ 2 ∂M.obsLaw
  have hwm : Measurable M.w := (Measure.measurable_rnDeriv M.occ M.ν0b).ennreal_toReal
  have hwo : ∀ᵐ o : O ∂M.obsLaw, M.w o.1 ≤ Cw :=
    ae_of_ae_map measurable_fst.aemeasurable ((obs_state M hM).symm ▸ hw)
  have he : ∀ᵐ o ∂M.obsLaw, M.η o.1 o.2.1 ≤ Cη := eta_obs_le M hM Cη hη
  have hwb : ∀ᵐ o : O ∂M.obsLaw, ‖M.w o.1‖ ≤ Cw := by
    filter_upwards [hwo] with o ho
    have hwpos : 0 ≤ M.w o.1 := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg hwpos]
    exact ho
  have hwhN : ∀ s, ‖wh s‖ ≤ Cw := fun s => by
    rw [Real.norm_of_nonneg (hwhb s).1]; exact (hwhb s).2
  have hqhN : ∀ x, ‖qh x‖ ≤ B := fun x => by
    rw [Real.norm_of_nonneg (hqhb x).1]; exact (hqhb x).2
  have hqB := q_bounds M hM
  have hqabs : ∃ C : ℝ, ∀ x, |M.q x| ≤ C :=
    ⟨returnBound M, fun x => by simpa [Real.norm_eq_abs] using hqB.2 x⟩
  have hqhabs : ∃ C : ℝ, ∀ x, |qh x| ≤ C :=
    ⟨B, fun x => by simpa [Real.norm_eq_abs] using hqhN x⟩
  have hwhabs : ∃ C : ℝ, ∀ s, |wh s| ≤ C :=
    ⟨Cw, fun s => by simpa [Real.norm_eq_abs] using hwhN s⟩
  have i1 : Integrable (M.ψ wh qh) M.obsLaw :=
    score_integrable M hM hwh hqh hCw.le (Eventually.of_forall fun o => hwhN o.1) hqhN he
  have i2 : Integrable (M.ψ M.w qh) M.obsLaw :=
    score_integrable M hM hwm hqh hCw.le hwb hqhN he
  have i3 : Integrable (M.ψ wh M.q) M.obsLaw :=
    score_integrable M hM hwh hqB.1 hCw.le (Eventually.of_forall fun o => hwhN o.1) hqB.2 he
  have i4 : Integrable (M.ψ M.w M.q) M.obsLaw :=
    score_integrable M hM hwm hqB.1 hCw.le hwb hqB.2 he
  have hWQ := right_weight_score M hM qh hqh hqhabs
  have hWtrue := right_weight_score M hM M.q hqB.1 hqabs
  have hQtrue := (true_q_score M hM wh hwh hwhabs).trans (initial_value_formula M hM)
  have ip12 : Integrable (fun o => M.ψ wh qh o - M.ψ M.w qh o) M.obsLaw := i1.sub i2
  have ip34 : Integrable (fun o => M.ψ wh M.q o - M.ψ M.w M.q o) M.obsLaw := i3.sub i4
  have hbias : (∫ o, U o * Z o ∂M.obsLaw) = (∫ o, M.ψ wh qh o ∂M.obsLaw) - M.ρ := by
    calc
      _ = ∫ o, (M.ψ wh qh o - M.ψ M.w qh o) -
          (M.ψ wh M.q o - M.ψ M.w M.q o) ∂M.obsLaw := by
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        unfold U W Z Q V dw dq stateActionOf Model.ψ
        rw [show M.vOf' M.q = M.v by rfl]
        ring
      _ = _ := by
        rw [integral_sub ip12 ip34, integral_sub i1 i2, integral_sub i3 i4, hWQ, hQtrue, hWtrue]
        ring
  have hdm : Measurable dw := hwh.sub hwm
  have hqm : Measurable dq := hqh.sub hqB.1
  have hWm : Measurable W := hdm.comp measurable_fst
  have hQm : Measurable Q := (hqm.comp measurable_stateActionOf).neg
  have hUm : Measurable U := hWm.mul (eta_obs_measurable M)
  obtain ⟨hvqm, hvqb⟩ := eval_bounded M hM hqh hqhN
  obtain ⟨hvM, hvB⟩ := v_bounds M hM
  have hn : Measurable (fun o : O => o.2.2.2) := by fun_prop
  have hVm : Measurable V := (hvqm.sub hvM).comp hn
  have hWN : ∀ᵐ o ∂M.obsLaw, ‖W o‖ ≤ Cw := by
    filter_upwards [hwo] with o ho
    change |wh o.1 - M.w o.1| ≤ Cw
    have hwpos : 0 ≤ M.w o.1 := ENNReal.toReal_nonneg
    exact abs_le.mpr ⟨by linarith [(hwhb o.1).1], by linarith [(hwhb o.1).2]⟩
  have hUN : ∀ᵐ o ∂M.obsLaw, ‖U o‖ ≤ Cη * ‖W o‖ := by
    filter_upwards [he] with o ho
    unfold U
    have hpos : 0 ≤ M.η o.1 o.2.1 := ENNReal.toReal_nonneg
    rw [norm_mul, Real.norm_of_nonneg hpos, mul_comm Cη]
    exact mul_le_mul_of_nonneg_left ho (norm_nonneg _)
  have hW : MemLp W 2 M.obsLaw := MemLp.of_bound hWm.aestronglyMeasurable Cw hWN
  have hU : MemLp U 2 M.obsLaw := MemLp.of_bound hUm.aestronglyMeasurable (Cη * Cw) (by
    filter_upwards [hUN, hWN] with o hu hw
    exact hu.trans (mul_le_mul_of_nonneg_left hw hCη.le))
  have hQ : MemLp Q 2 M.obsLaw := MemLp.of_bound hQm.aestronglyMeasurable (B + returnBound M) (by
    refine Eventually.of_forall fun o => ?_
    unfold Q dq
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (add_le_add (hqhN _) (hqB.2 _)))
  have hV : MemLp V 2 M.obsLaw := MemLp.of_bound hVm.aestronglyMeasurable (B + returnBound M) (by
    exact Eventually.of_forall fun o => (norm_sub_le _ _).trans (add_le_add (hvqb _) (hvB _)))
  have hZ : MemLp Z 2 M.obsLaw := hQ.add (hV.const_mul M.γ)
  have hWroot : √(sqInt W) = M.normS dw := by
    change √(∫ o : O, dw o.1 ^ 2 ∂M.obsLaw) = _
    rw [← integral_map measurable_fst.aemeasurable (hdm.pow_const 2).aestronglyMeasurable, obs_state M hM]
    rfl
  have hUroot : √(sqInt U) ≤ Cη * M.normS dw := by
    have hs := (MixedBiasSupport.square_domination hUm hW.integrable_sq hCη.le hUN).2
    change sqInt U ≤ Cη ^ 2 * sqInt W at hs
    have hr := Real.sqrt_le_sqrt hs
    rwa [Real.sqrt_mul (sq_nonneg Cη), Real.sqrt_sq hCη.le, hWroot] at hr
  have hQroot : √(sqInt Q) = M.normSA dq := by
    change √(∫ o : O, (-(dq (stateActionOf o))) ^ 2 ∂M.obsLaw) = _
    simp only [neg_sq]
    rw [← integral_map measurable_stateActionOf.aemeasurable (hqm.pow_const 2).aestronglyMeasurable]
    rw [show M.obsLaw.map stateActionOf = M.ν0b ⊗ₘ M.πb from obs_state_action M hM]
    rfl
  have hVroot : √(sqInt V) ≤ √(CS' * Cη) * M.normSA dq :=
    MixedBiasSupport.accepted_jensen M hM CS' Cη hCS' hCη hS' hη qh hqh hqhabs
  have hVscaled : √(sqInt (fun o => M.γ * V o)) = M.γ * √(sqInt V) := by
    simp only [sqInt, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg M.γ),
      Real.sqrt_sq hM.γ_nonneg]
  have hsum : √(sqInt Z) ≤ √(sqInt Q) + √(sqInt (fun o => M.γ * V o)) := by
    have hs := Real.sqrt_le_sqrt (MixedBiasSupport.square_add_integral hQ (hV.const_mul M.γ))
    exact (hs.trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))
  have hZroot : √(sqInt Z) ≤ (1 + M.γ * √(CS' * Cη)) * M.normSA dq := by
    rw [hQroot, hVscaled] at hsum
    calc
      _ ≤ M.normSA dq + M.γ * √(sqInt V) := hsum
      _ ≤ M.normSA dq + M.γ * (√(CS' * Cη) * M.normSA dq) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hVroot hM.γ_nonneg)
      _ = _ := by ring
  rw [← hbias]
  calc
    _ ≤ √(sqInt U) * √(sqInt Z) := abs_integral_mul_le_L2 hU hZ
    _ ≤ (Cη * M.normS dw) * ((1 + M.γ * √(CS' * Cη)) * M.normSA dq) :=
      mul_le_mul hUroot hZroot (Real.sqrt_nonneg _) (mul_nonneg hCη.le (Real.sqrt_nonneg _))
    _ = _ := by ring

end OffPolicyDRL.CrossFit.Occupancy
end MixedBiasPacket

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open OffPolicyDRL.CrossFit

theorem solution {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSpace.CountablyGenerated A] (M : Model S A) (hM : M.Standing)
    (Cw CS' Cη : ℝ) (hCw : 0 < Cw) (hCS' : 0 < CS') (hCη : 0 < Cη)
    (hw : ∀ᵐ s ∂M.ν0b, M.w s ≤ Cw)
    (hS' : M.obsLaw.map (fun o => o.2.2.2) ≤ ENNReal.ofReal CS' • M.ν0b)
    (hη : ∀ᵐ x ∂(M.ν0b ⊗ₘ M.πb), M.η x.1 x.2 ≤ Cη)
    (wh : S → ℝ) (hwh : Measurable wh) (hwhb : ∀ s, 0 ≤ wh s ∧ wh s ≤ Cw)
    (qh : S × A → ℝ) (hqh : Measurable qh)
    (hqhb : ∀ x, 0 ≤ qh x ∧ qh x ≤ M.Rmax / (1 - M.γ)) :
    |∫ o, M.ψ wh qh o ∂M.obsLaw - M.ρ| ≤
      (Cη + M.γ * Cη * √(CS' * Cη)) * M.normS (fun s => wh s - M.w s) *
        M.normSA (fun x => qh x - M.q x) :=
  Occupancy.mixed_bias_bound M hM Cw CS' Cη hCw hCS' hCη hw hS' hη wh hwh hwhb qh hqh hqhb
