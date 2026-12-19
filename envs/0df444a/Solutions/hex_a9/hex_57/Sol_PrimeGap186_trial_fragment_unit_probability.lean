-- Prove2me | solution 1 for PrimeGap186.trial_fragment_unit_probability
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T13:02:01.351648+00:00
-- url     : https://prove2.me/submissions/23557c4b-0460-45a5-a288-6b1e9017d841

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_0d.hex_7b.Thm_PrimeGap186_dyadic_poisson_mean_measure
import Theorems.hex_6a.hex_da.Thm_PrimeGap186_trial_fragment_renewal_identity
import Theorems.hex_b2.hex_9b.Thm_PrimeGap186_renewal_unit_probability
open MeasureTheory Set PrimeGap186
open scoped ENNReal
noncomputable section
namespace UnitSupport
abbrev A := FiniteMeasure ℝ
abbrev W := ℤ → A
def D (i : ℤ) := Ioc ((2:ℝ)^i) ((2:ℝ)^(i+1))
def M (ω : W) := Measure.sum (fun i => (ω i : Measure ℝ))
lemma ev {S : Set ℝ} (hs : MeasurableSet S) (i : ℤ) :
    Measurable (fun ω : W => (ω i : Measure ℝ) S) :=
  (Measure.measurable_coe hs).comp (measurable_subtype_coe.comp (measurable_pi_apply i))
lemma total {S : Set ℝ} (hs : MeasurableSet S) :
    Measurable (fun ω : W => M ω S) := by
  simp only [M,Measure.sum_apply_of_countable]
  exact Measurable.ennreal_tsum (fun i => ev hs i)
lemma frag : Measurable finiteFragments := by
  classical
  suffices h : Measurable (fun ω : W => (finiteFragments ω : Measure ℝ)) from
    h.subtype_mk (p := fun m => IsFiniteMeasure m) (h := fun ω => (finiteFragments ω).property)
  apply Measure.measurable_of_measurable_coe
  intro S hs
  have good : MeasurableSet {ω : W | IsFiniteMeasure (M ω)} := by
    simp only [isFiniteMeasure_iff]
    exact measurableSet_lt (total MeasurableSet.univ) measurable_const
  have eq (ω : W) : (finiteFragments ω : Measure ℝ) S =
      if IsFiniteMeasure (M ω) then M ω S else 0 := by
    unfold finiteFragments M
    split <;> simp_all [M]
  simp_rw [eq]
  exact Measurable.ite good (total hs) measurable_const
lemma apart : Pairwise (fun i j => Disjoint (D i) (D j)) := by
  have e (i j : ℤ) (h : i < j) : Disjoint (D i) (D j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge (hx.2.trans (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show i + 1 ≤ j by omega)))) hy.1
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · exact e i j h
  · exact (e j i h).symm
def P (ζ : ℝ) (i : ℤ) := finitePoissonLaw (cappedDyadicIntensity ζ i)
instance prob (ζ : ℝ) (i : ℤ) : IsProbabilityMeasure (P ζ i) :=
  (dyadic_poisson_mean_measure ζ i).1
def Q (ζ : ℝ) := Measure.infinitePi (P ζ)
lemma avg (ζ : ℝ) (i : ℤ) {S : Set ℝ} (hs : MeasurableSet S) :
    (∫⁻ ω, (ω i : Measure ℝ) S ∂Q ζ) = volume (S ∩ (D i ∩ Ioc 0 ζ)) := by
  have hm : Measurable (fun a : A => (a : Measure ℝ) S) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  unfold Q
  rw [← lintegral_map hm (measurable_pi_apply i), Measure.infinitePi_map_eval]
  exact (dyadic_poisson_mean_measure ζ i).2 S hs
lemma finite (ζ : ℝ) : ∀ᵐ ω ∂Q ζ, IsFiniteMeasure (M ω) := by
  have h : (∫⁻ ω, M ω univ ∂Q ζ) < ∞ := by
    simp only [M,Measure.sum_apply_of_countable]
    rw [lintegral_tsum (fun i => (ev MeasurableSet.univ i).aemeasurable)]
    simp_rw [avg ζ _ MeasurableSet.univ,univ_inter]
    have dis : Pairwise (fun i j => Disjoint (D i ∩ Ioc 0 ζ) (D j ∩ Ioc 0 ζ)) :=
      fun _ _ h => (apart h).mono inter_subset_left inter_subset_left
    rw [← measure_iUnion dis (fun i => measurableSet_Ioc.inter measurableSet_Ioc)]
    exact lt_of_le_of_lt (measure_mono (iUnion_subset (fun _ => inter_subset_right)))
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  filter_upwards [ae_lt_top (total MeasurableSet.univ) h.ne] with ω hω
  exact ⟨hω⟩
lemma actual (ω : W) (h : IsFiniteMeasure (M ω)) : (finiteFragments ω : Measure ℝ) = M ω := by
  classical
  have he : finiteFragments ω = (⟨M ω,h⟩ : A) := by
    change (if ht : IsFiniteMeasure (M ω) then (⟨M ω,ht⟩ : A) else (0 : A)) = _
    exact dif_pos h
  rw [he]
  rfl
lemma support (ζ : ℝ) : ∀ᵐ (a : A) ∂fragmentLaw ζ, (a : Measure ℝ) (Ioi ζ) = 0 := by
  change ∀ᵐ (a : A) ∂(Q ζ).map finiteFragments, (a : Measure ℝ) (Ioi ζ) = 0
  rw [ae_map_iff frag.aemeasurable]
  · have hall : ∀ᵐ ω ∂Q ζ, ∀ i, (ω i : Measure ℝ) (Ioi ζ) = 0 := by
      apply ae_all_iff.mpr
      intro i
      have z := avg ζ i (show MeasurableSet (Ioi ζ) from measurableSet_Ioi)
      have e : Ioi ζ ∩ (D i ∩ Ioc 0 ζ) = ∅ := by
        ext t; constructor
        · intro ht; exact (not_lt_of_ge ht.2.2.2 ht.1).elim
        · simp
      rw [e,measure_empty] at z
      exact (lintegral_eq_zero_iff (ev measurableSet_Ioi i)).mp z
    filter_upwards [hall,finite ζ] with ω h hω
    rw [actual _ hω]
    simp [M,Measure.sum_apply_of_countable,h]
  · exact ((Measure.measurable_coe measurableSet_Ioi).comp measurable_subtype_coe)
      (measurableSet_singleton 0)
end UnitSupport
open UnitSupport Filter
open scoped Topology
set_option maxHeartbeats 2000000 in
theorem solution : (fragmentLaw (trialLargestCap:ℝ)
      {x : FiniteMeasure ℝ | (x.mass:ℝ) < (trialLargestCap:ℝ)}).toReal =
      Real.exp (-Real.eulerMascheroniConstant) := by
  let k := (68225:ℕ)
  let h := (trialMesh:ℝ)
  let ζ := (trialLargestCap:ℝ)
  have hh : 0 < h := by norm_num [h,trialMesh]
  have hk : 0 < (k:ℝ) := by norm_num [k]
  have ez : ζ = (k:ℝ)*h := by norm_num [ζ,k,h,trialLargestCap]
  have hζ : 0 < ζ := ez.symm ▸ mul_pos hk hh
  let μ := fragmentLaw ζ
  haveI hp : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure ((Measure.infinitePi (P ζ)).map finiteFragments)
    exact Measure.isProbabilityMeasure_map frag.aemeasurable
  let S := fun u : ℝ => {x : A | (x.mass:ℝ)/h < u}
  let F := fun u => (μ (S u)).toReal
  have hs : Monotone S := fun _ _ hab _ hx => lt_of_lt_of_le hx hab
  have hm : Monotone F := fun _ _ hab =>
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hs hab))
  have hz (x : ℝ) (hx : x ≤ 0) : F x = 0 := by
    have e : S x = ∅ := Set.eq_empty_of_forall_notMem fun a ha =>
      (not_lt_of_ge (div_nonneg (show 0 ≤ (a.mass:ℝ) by positivity) hh.le)) (lt_of_lt_of_le ha hx)
    simp [F,e]
  have ht : Tendsto F atTop (𝓝 1) := by
    have t := tendsto_measure_iUnion_atTop (μ := μ) hs
    have e : (⋃ x, S x) = univ := Set.eq_univ_of_forall (fun a =>
      Set.mem_iUnion.mpr ⟨_,lt_add_one ((a.mass:ℝ)/h)⟩)
    rw [e,measure_univ] at t
    simpa [F,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t
  let c := Real.exp Real.eulerMascheroniConstant * ζ
  let R := fun u : ℝ => (trialPhysicalMeasure {x : A | (x.mass:ℝ)/h < u ∧
        (x : Measure ℝ) (Ioi ((k:ℝ)*h)) = 0}).toReal / h
  have eR (u : ℝ) : R u = (c/h) * F u := by
    have e : μ {x : A | (x.mass:ℝ)/h < u ∧ (x : Measure ℝ) (Ioi ((k:ℝ)*h)) = 0} =
        μ (S u) := by
      apply measure_congr
      filter_upwards [support ζ] with a ha
      change ((a.mass:ℝ)/h < u ∧ (a : Measure ℝ) (Ioi ((k:ℝ)*h)) = 0) = ((a.mass:ℝ)/h < u)
      simp only [← ez,ha,and_true]
    change ((ENNReal.ofReal c • μ) _).toReal / h = _
    rw [Measure.smul_apply,smul_eq_mul,e,ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (show 0 ≤ c by unfold c; positivity)]
    unfold F
    ring
  have hr (x : ℝ) (hx : 0 < x) : x * F x = ∫ y in (0:ℝ)..x, 2 * F y - F (y-k) := by
    have r : x * R x = ∫ y in (0:ℝ)..x, 2 * R y - R (y-k) :=
      trial_fragment_renewal_identity k (by simp [k]) x hx
    apply mul_left_cancel₀ (show c/h ≠ 0 by unfold c; positivity)
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [eR] at r
    rw [show c / h * (x * F x) = x * (c/h * F x) by ring,r]
    apply intervalIntegral.integral_congr
    intro y _
    ring
  have e : S (k:ℝ) = {x : A | (x.mass:ℝ) < ζ} := by
    ext x; simp only [S, Set.mem_setOf_eq,div_lt_iff₀ hh,ez]
  have result := renewal_unit_probability (k:ℝ) hk F hm hz ht hr
  unfold F at result
  rw [e] at result
  exact result
