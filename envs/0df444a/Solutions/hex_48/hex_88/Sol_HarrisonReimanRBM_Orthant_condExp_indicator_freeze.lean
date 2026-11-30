-- Prove2me | solution 1 for HarrisonReimanRBM.Orthant.condExp_indicator_freeze
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:33:02.325215+00:00
-- url     : https://prove2.me/submissions/c4cca00c-fced-46bb-ae3e-b3674bcb54ed

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RBMFrz

lemma key {Ω α β : Type} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {U : Ω → α} (hU : Measurable[m] U) {V : Ω → β} (hV : Measurable V)
    (hind : Indep m (MeasurableSpace.comap V inferInstance) P)
    {S : Set (α × β)} (hS : MeasurableSet S) {A : Set Ω} (hA : MeasurableSet[m] A) :
    P (A ∩ {ω | (U ω, V ω) ∈ S}) = ∫⁻ ω in A, (P.map V) {v | (U ω, v) ∈ S} ∂P := by
  have hp : Measurable[m] (fun ω => ω ∈ A) := (@measurableSet_setOfPred Ω m (fun ω => ω ∈ A)).mp hA
  have hRm : Measurable[m] (fun ω => (ω ∈ A, U ω)) := hp.prodMk hU
  have hR : Measurable (fun ω => (ω ∈ A, U ω)) := hRm.mono hm le_rfl
  have hI : IndepFun (fun ω => (ω ∈ A, U ω)) V P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind hRm.comap_le
  rw [indepFun_iff_map_prod_eq_prod_map_map hR.aemeasurable hV.aemeasurable] at hI
  set T : Set ((Prop × α) × β) := {x | x.1.1 ∧ (x.1.2, x.2) ∈ S} with hTdef
  have hT : MeasurableSet T := by
    have h1 : MeasurableSet {x : (Prop × α) × β | x.1.1} :=
      measurableSet_setOfPred.mpr (measurable_id.comp (measurable_fst.comp measurable_fst))
    have h2 : MeasurableSet {x : (Prop × α) × β | (x.1.2, x.2) ∈ S} :=
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd) hS
    exact h1.inter h2
  have hset : A ∩ {ω | (U ω, V ω) ∈ S} =
      (fun ω => ((ω ∈ A, U ω), V ω)) ⁻¹' T := by
    ext ω; simp [hTdef]
  haveI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  rw [hset, ← Measure.map_apply (hR.prodMk hV) hT, hI, Measure.prod_apply hT,
    lintegral_map (measurable_measure_prodMk_left hT) hR,
    ← lintegral_indicator (hm _ hA)]
  congr 1
  funext ω
  by_cases hω : ω ∈ A
  · rw [Set.indicator_of_mem hω]
    congr 1
    ext v; simp [hTdef, hω]
  · rw [Set.indicator_of_notMem hω]
    have : Prod.mk (ω ∈ A, U ω) ⁻¹' T = ∅ := by
      ext v; simp [hTdef, hω]
    rw [this, measure_empty]

end RBMFrz

theorem solution {Ω α β : Type} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P]
    (hm : m ≤ mΩ) {U : Ω → α} (hU : Measurable[m] U) {V : Ω → β} (hV : Measurable V)
    (hind : Indep m (MeasurableSpace.comap V inferInstance) P)
    {S : Set (α × β)} (hS : MeasurableSet S) :
    P[Set.indicator {ω | (U ω, V ω) ∈ S} (fun _ => (1 : ℝ)) | m]
      =ᵐ[P] fun ω => ((P.map V) {v | (U ω, v) ∈ S}).toReal := by
  haveI : IsProbabilityMeasure (P.map V) := Measure.isProbabilityMeasure_map hV.aemeasurable
  set g : α → ℝ≥0∞ := fun a => (P.map V) {v | (a, v) ∈ S} with hgdef
  have hg : Measurable g := measurable_measure_prodMk_left hS
  have hgm : Measurable[m] (fun ω => (g (U ω)).toReal) := (hg.comp hU).ennreal_toReal
  have hgm' : Measurable (fun ω => (g (U ω)).toReal) := hgm.mono hm le_rfl
  have hE : MeasurableSet {ω | (U ω, V ω) ∈ S} := ((hU.mono hm le_rfl).prodMk hV) hS
  have hgle : ∀ a, g a ≤ 1 := fun a => prob_le_one
  have hbd : ∀ ω, ‖(g (U ω)).toReal‖ ≤ 1 := by
    intro ω
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hgle (U ω))
  have hgint : Integrable (fun ω => (g (U ω)).toReal) P :=
    Integrable.of_bound hgm'.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbd)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm ((integrable_const (1 : ℝ)).indicator hE)
    (fun s _ _ => hgint.integrableOn) ?_ ⟨_, hgm.stronglyMeasurable, Filter.EventuallyEq.rfl⟩).symm
  intro A hA _
  rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
    integral_toReal (f := fun ω => g (U ω)) (μ := P.restrict A) (hg.comp (hU.mono hm le_rfl)).aemeasurable
      (Filter.Eventually.of_forall fun ω => (hgle _).trans_lt ENNReal.one_lt_top),
    Measure.real, RBMFrz.key P hm hU hV hind hS hA]
