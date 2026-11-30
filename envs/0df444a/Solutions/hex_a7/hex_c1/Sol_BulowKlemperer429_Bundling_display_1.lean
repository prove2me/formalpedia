-- Prove2me | solution 1 for BulowKlemperer429.Bundling.display_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:20:52.383745+00:00
-- url     : https://prove2.me/submissions/e0b4d784-fc0b-4795-b63d-699a01b8a751

import Mathlib
import Definitions.hex_ae.hex_31.Def_BulowKlemperer429_Bundling_Residual
import Definitions.hex_10.hex_d1.Def_BulowKlemperer429_Bundling_Revenue
import Definitions.hex_11.hex_2d.Def_BulowKlemperer429_Bundling_Variation
import Definitions.hex_07.hex_ca.Def_MultiItemRev_BundlingOpt_Model
import Theorems.hex_2b.hex_c3.Thm_BulowKlemperer429_Bundling_lemma_3_1
import Theorems.hex_c9.hex_1f.Thm_BulowKlemperer429_Bundling_lemma_3_2
import Theorems.hex_77.hex_c7.Thm_BulowKlemperer429_Bundling_lemma_3_3
open MeasureTheory Filter Topology
open scoped NNReal ENNReal
set_option autoImplicit false
namespace BK_D1
open BulowKlemperer429.Bundling MultiItemRev.BundlingOpt
variable {ι : Type} [Fintype ι]
lemma payoff_diff (M : Mechanism ι) (hM : IsAdmissible M) (v v' : ι → ℝ≥0) :
    buyerPayoff M v' - buyerPayoff M v ≤ ∑ i, |((v' i : ℝ) - v i)| := by
  have hIC := hM.2.1 v v'
  have hfeas := hM.1
  unfold buyerPayoff at *
  have : ∑ i, M.q v' i * (v' i : ℝ) - ∑ i, M.q v' i * (v i : ℝ) ≤
      ∑ i, |((v' i : ℝ) - v i)| := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    obtain ⟨h0, h1⟩ := hfeas v' i
    calc M.q v' i * ((v' i:ℝ) - v i) ≤ |M.q v' i * ((v' i:ℝ) - v i)| := le_abs_self _
      _ = M.q v' i * |((v' i:ℝ) - v i)| := by rw [abs_mul, abs_of_nonneg h0]
      _ ≤ 1 * |((v' i:ℝ) - v i)| := by gcongr
      _ = _ := one_mul _
  linarith
lemma payoff_continuous (M : Mechanism ι) (hM : IsAdmissible M) :
    Continuous (buyerPayoff M) := by
  have hL : LipschitzWith (Fintype.card ι : ℝ≥0) (buyerPayoff M) := by
    apply LipschitzWith.of_dist_le_mul
    intro v v'
    rw [Real.dist_eq]
    have h1 := payoff_diff M hM v' v
    have h2 := payoff_diff M hM v v'
    have h3 : ∑ i, |((v' i : ℝ) - v i)| = ∑ i, |((v i : ℝ) - v' i)| :=
      Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
    have h4 : ∑ i, |((v i : ℝ) - v' i)| ≤ (Fintype.card ι : ℝ) * dist v v' := by
      calc ∑ i, |((v i : ℝ) - v' i)| = ∑ i, dist (v i) (v' i) :=
            Finset.sum_congr rfl fun i _ => (NNReal.dist_eq _ _).symm
        _ ≤ ∑ _i : ι, dist v v' := Finset.sum_le_sum fun i _ => dist_le_pi_dist v v' i
        _ = _ := by simp
    rw [abs_sub_le_iff]
    push_cast
    constructor <;> linarith
  exact hL.continuous
lemma residual_continuous (M : Mechanism ι) (hM : IsAdmissible M) :
    Continuous (residual M) := by
  unfold BulowKlemperer429.Bundling.residual
  exact (continuous_finsetSum _ fun j _ =>
    NNReal.continuous_coe.comp (continuous_apply j)).sub (payoff_continuous M hM)
lemma residual_eq (M : Mechanism ι) (v : ι → ℝ≥0) :
    residual M v = unallocated M v + M.s v := by
  unfold BulowKlemperer429.Bundling.residual unallocated buyerPayoff
  rw [show ∑ j, (v j : ℝ) * (1 - M.q v j) = ∑ j, (v j : ℝ) - ∑ j, M.q v j * (v j : ℝ) by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by ring]
  ring
lemma unallocated_nonneg (M : Mechanism ι) (hM : IsAdmissible M) (v : ι → ℝ≥0) :
    0 ≤ unallocated M v :=
  Finset.sum_nonneg fun j _ => mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.2 (hM.1 v j).2)
lemma slice_eq [DecidableEq ι] (M : Mechanism ι) (v : ι → ℝ≥0) (j : ι) (z : ℝ) :
    residualSlice M v j z = residual M (Function.update v j z.toNNReal) := by
  unfold residualSlice
  congr
  exact Subsingleton.elim _ _
lemma slice_update [DecidableEq ι] (M : Mechanism ι) (v : ι → ℝ≥0) (j : ι) (x : ℝ≥0) :
    residualSlice M (Function.update v j x) j = residualSlice M v j := by
  funext z
  rw [slice_eq, slice_eq, Function.update_idem]
lemma real_update [DecidableEq ι] (M : Mechanism ι) (v : ι → ℝ) (j : ι) (x : ℝ) :
    residualReal M (Function.update v j x) =
      residualSlice M (fun i => (v i).toNNReal) j x := by
  rw [slice_eq]
  unfold residualReal
  congr 1
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp [Function.update_of_ne hi]
lemma real_coe (M : Mechanism ι) (v : ι → ℝ≥0) :
    residualReal M (fun i => (v i : ℝ)) = residual M v := by
  unfold residualReal
  simp
lemma slice_continuous (M : Mechanism ι) (hM : IsAdmissible M) (v : ι → ℝ≥0) (j : ι) :
    Continuous (residualSlice M v j) := by
  classical
  have : residualSlice M v j = fun z => residual M (Function.update v j z.toNNReal) := by
    funext z; exact slice_eq M v j z
  rw [this]
  exact (residual_continuous M hM).comp
    (continuous_const.update j continuous_real_toNNReal)
lemma slice_concave (M : Mechanism ι)
    (hconc : ConcaveOn ℝ {v : ι → ℝ | ∀ j, 0 ≤ v j} (residualReal M))
    (v : ι → ℝ≥0) (j : ι) :
    ConcaveOn ℝ (Set.Ici 0) (residualSlice M v j) := by
  classical
  set c : ι → ℝ := fun i => (v i : ℝ) with hc
  have hcv : (fun i => (c i).toNNReal) = v := by funext i; simp [c]
  have hP : ∀ z : ℝ, residualSlice M v j z = residualReal M (Function.update c j z) := by
    intro z
    rw [real_update, hcv]
  have hmem : ∀ z : ℝ, 0 ≤ z → Function.update c j z ∈ {v : ι → ℝ | ∀ j, 0 ≤ v j} := by
    intro z hz i
    by_cases hi : i = j
    · subst hi; simpa using hz
    · simp [Function.update_of_ne hi, c]
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have := hconc.2 (hmem x hx) (hmem y hy) ha hb hab
  rw [hP, hP, hP]
  convert this using 2
  funext i
  by_cases hi : i = j
  · subst hi; simp
  · simp only [Function.update_of_ne hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← add_mul, hab, one_mul]
lemma mp_update [DecidableEq ι] (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)]
    (j : ι) :
    MeasurePreserving (fun p : (ι → ℝ≥0) × ℝ≥0 => Function.update p.1 j p.2)
      ((Measure.pi ν).prod (ν j)) (Measure.pi ν) := by
  have hmeas : Measurable (fun p : (ι → ℝ≥0) × ℝ≥0 => Function.update p.1 j p.2) :=
    measurable_update'
  refine ⟨hmeas, ?_⟩
  have key : ∀ F : (ι → ℝ≥0) → ℝ≥0∞, Measurable F →
      ∫⁻ v, ∫⁻ x, F (Function.update v j x) ∂ν j ∂Measure.pi ν = ∫⁻ v, F v ∂Measure.pi ν := by
    intro F hF
    have h1 : (∫⋯∫⁻_{j}, F ∂ν) = fun v => ∫⁻ x, F (Function.update v j x) ∂ν j :=
      lmarginal_singleton F j
    have hG : Measurable (fun v => ∫⁻ x, F (Function.update v j x) ∂ν j) := by
      rw [← h1]; exact hF.lmarginal ν
    apply lintegral_eq_of_lmarginal_eq {j} hG hF
    rw [h1, lmarginal_singleton]
    funext v
    simp only [Function.update_idem]
    rw [lintegral_const]
    simp
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.prod_apply (hmeas hA)]
  have := key (A.indicator 1) (measurable_one.indicator hA)
  rw [lintegral_indicator_one hA] at this
  rw [← this]
  congr 1
  funext v
  have hS : MeasurableSet (Prod.mk v ⁻¹'
      ((fun p : (ι → ℝ≥0) × ℝ≥0 => Function.update p.1 j p.2) ⁻¹' A)) :=
    measurable_prodMk_left (hmeas hA)
  rw [← lintegral_indicator_one hS]
  congr 1
lemma variation_map {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (φ : α → β) (hφ : Measurable φ)
    (h : β → ℝ) (hh : Measurable h) :
    variation (μ.map φ) h = variation μ (fun a => h (φ a)) := by
  unfold variation
  congr 1
  rw [Measure.map_prod_map μ μ hφ hφ, integral_map (hφ.prodMap hφ).aemeasurable]
  · rfl
  · exact ((hh.comp measurable_fst).sub (hh.comp measurable_snd)).abs.aestronglyMeasurable
lemma variation_nonneg {α : Type} [MeasurableSpace α] (μ : Measure α) (h : α → ℝ) :
    0 ≤ variation μ h := by
  unfold variation
  exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)
noncomputable def slopeApprox (M : Mechanism ι) (j : ι) (n : ℕ) (v : ι → ℝ≥0) : ℝ :=
  slope (residualSlice M v j) (v j) ((v j : ℝ) + 1 / ((n : ℝ) + 1))
lemma slopeApprox_continuous (M : Mechanism ι) (hM : IsAdmissible M) (j : ι) (n : ℕ) :
    Continuous (slopeApprox M j n) := by
  classical
  have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have : slopeApprox M j n = fun v =>
      (residual M (Function.update v j ((v j : ℝ) + 1 / ((n : ℝ) + 1)).toNNReal) -
        residual M (Function.update v j ((v j : ℝ)).toNNReal)) / (1 / ((n : ℝ) + 1)) := by
    funext v
    unfold slopeApprox
    rw [slope_def_field, slice_eq, slice_eq]
    congr 1
    ring
  rw [this]
  apply Continuous.div_const
  apply Continuous.sub
  · exact (residual_continuous M hM).comp (continuous_id.update j
      (continuous_real_toNNReal.comp
        ((NNReal.continuous_coe.comp (continuous_apply j)).add continuous_const)))
  · exact (residual_continuous M hM).comp (continuous_id.update j
      (continuous_real_toNNReal.comp (NNReal.continuous_coe.comp (continuous_apply j))))
lemma slopeApprox_tendsto (M : Mechanism ι) (hM : IsAdmissible M) (hNPT : IsNPT M)
    (j : ι) (v : ι → ℝ≥0) :
    Tendsto (fun n => slopeApprox M j n v) atTop
      (𝓝 (rightDeriv (residualSlice M v j) (v j))) := by
  have hd := ((lemma_3_1 M hM hNPT).2.2.2 v j).1
  rw [hasDerivWithinAt_iff_tendsto_slope] at hd
  apply hd.comp
  apply tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (tendsto_const_nhds (x := (v j : ℝ))).add this
  · exact Eventually.of_forall fun n =>
      ⟨by simp only [Set.mem_Ioi]; linarith [show (0:ℝ) < 1 / ((n : ℝ) + 1) by positivity],
       by simp only [Set.mem_singleton_iff]; linarith [show (0:ℝ) < 1 / ((n : ℝ) + 1) by positivity]⟩
lemma slopeApprox_nonneg (M : Mechanism ι) (hM : IsAdmissible M) (hNPT : IsNPT M)
    (j : ι) (n : ℕ) (v : ι → ℝ≥0) : 0 ≤ slopeApprox M j n v := by
  have hmono := (lemma_3_1 M hM hNPT).2.1 v j
  have hc : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  unfold slopeApprox
  rw [slope_def_field]
  apply div_nonneg
  · apply sub_nonneg.2
    apply hmono (Set.mem_Ici.2 (NNReal.coe_nonneg _)) (Set.mem_Ici.2 (by positivity))
    linarith
  · linarith
noncomputable def fj (M : Mechanism ι) (j : ι) (v : ι → ℝ≥0) : ℝ :=
  (v j : ℝ) * rightDeriv (residualSlice M v j) (v j)
lemma fj_measurable (M : Mechanism ι) (hM : IsAdmissible M) (hNPT : IsNPT M) (j : ι) :
    Measurable (fj M j) := by
  have hD : Measurable (fun v : ι → ℝ≥0 => rightDeriv (residualSlice M v j) (v j)) := by
    apply measurable_of_tendsto_metrizable (f := fun n => slopeApprox M j n)
    · intro n; exact (slopeApprox_continuous M hM j n).measurable
    · rw [tendsto_pi_nhds]; intro v; exact slopeApprox_tendsto M hM hNPT j v
  exact ((NNReal.continuous_coe.comp (continuous_apply j)).measurable).mul hD
lemma fj_nonneg (M : Mechanism ι) (hM : IsAdmissible M) (hNPT : IsNPT M) (j : ι)
    (v : ι → ℝ≥0) : 0 ≤ fj M j v := by
  unfold fj
  apply mul_nonneg (NNReal.coe_nonneg _)
  exact ge_of_tendsto' (slopeApprox_tendsto M hM hNPT j v)
    (fun n => slopeApprox_nonneg M hM hNPT j n v)
lemma sum_fj_le (M : Mechanism ι) (hM : IsAdmissible M) (hNPT : IsNPT M) (v : ι → ℝ≥0) :
    ∑ j, fj M j v ≤ unallocated M v := by
  unfold unallocated
  apply Finset.sum_le_sum
  intro j _
  unfold fj
  exact mul_le_mul_of_nonneg_left ((lemma_3_1 M hM hNPT).2.2.2 v j).2 (NNReal.coe_nonneg _)
lemma fj_le (M : Mechanism ι) (hM : IsAdmissible M) (hNPT : IsNPT M) (C : ℝ)
    (hC : ∀ v, residual M v ≤ C) (j : ι) (v : ι → ℝ≥0) : fj M j v ≤ C := by
  calc fj M j v ≤ ∑ i, fj M i v :=
        Finset.single_le_sum (f := fun i => fj M i v)
          (fun i _ => fj_nonneg M hM hNPT i v) (Finset.mem_univ j)
    _ ≤ unallocated M v := sum_fj_le M hM hNPT v
    _ ≤ residual M v := by rw [residual_eq]; linarith [hNPT v]
    _ ≤ C := hC v
end BK_D1
open BulowKlemperer429.Bundling MultiItemRev.BundlingOpt BK_D1
theorem solution {ι : Type} [Fintype ι]
    (ν : ι → Measure ℝ≥0) [∀ j, IsProbabilityMeasure (ν j)]
    (hreg : ∀ j, IsRegular (ν j))
    (M : MultiItemRev.BundlingOpt.Mechanism ι)
    (hM : MultiItemRev.BundlingOpt.IsAdmissible M)
    (hNPT : MultiItemRev.BundlingOpt.IsNPT M)
    (hbounded : ∃ C : ℝ, ∀ v, residual M v ≤ C) :
    variation (Measure.pi ν) (residual M) ≤
      ∫ v, unallocated M v ∂Measure.pi ν := by
  classical
  obtain ⟨C, hC⟩ := hbounded
  have h31 := lemma_3_1 M hM hNPT
  have hres0 : ∀ v, 0 ≤ residual M v := fun v => by
    rw [residual_eq]; linarith [unallocated_nonneg M hM v, hNPT v]
  set ν' : ι → Measure ℝ := fun j => (ν j).map (fun x : ℝ≥0 => (x : ℝ)) with hν'
  have : ∀ j, IsProbabilityMeasure (ν' j) := fun j =>
    Measure.isProbabilityMeasure_map measurable_coe_nnreal_real.aemeasurable
  have hpi : Measure.pi ν' = (Measure.pi ν).map (fun v i => (v i : ℝ)) :=
    (Measure.pi_map_pi (fun i => measurable_coe_nnreal_real.aemeasurable)).symm
  have hcoeV : Measurable (fun (v : ι → ℝ≥0) (i : ι) => (v i : ℝ)) :=
    measurable_pi_lambda _ fun i => measurable_coe_nnreal_real.comp (measurable_pi_apply i)
  have hrealCont : Continuous (residualReal M) := by
    unfold residualReal
    exact (residual_continuous M hM).comp
      (continuous_pi fun i => continuous_real_toNNReal.comp (continuous_apply i))
  have hstep1 : variation (Measure.pi ν) (residual M) = variation (Measure.pi ν') (residualReal M) := by
    rw [hpi, variation_map _ _ hcoeV _ hrealCont.measurable]
    congr 1
    funext v
    exact (real_coe M v).symm
  have hint : Integrable (residualReal M) (Measure.pi ν') := by
    refine Integrable.of_bound hrealCont.aestronglyMeasurable C (Eventually.of_forall fun v => ?_)
    unfold residualReal
    rw [Real.norm_eq_abs, abs_of_nonneg (hres0 _)]
    exact hC _
  have hstep2 := lemma_3_3 ν' (residualReal M) hint
  let Ψ : ι → (ι → ℝ≥0) → ℝ := fun j v => ∫ x, fj M j (Function.update v j x) ∂ν j
  have hfjT : ∀ j, Measurable (fun p : (ι → ℝ≥0) × ℝ≥0 => fj M j (Function.update p.1 j p.2)) :=
    fun j => (fj_measurable M hM hNPT j).comp measurable_update'
  have hΨmeas : ∀ j, StronglyMeasurable (Ψ j) := fun j =>
    StronglyMeasurable.integral_prod_right (f := fun v x => fj M j (Function.update v j x))
      (hfjT j).stronglyMeasurable
  have hΨbound : ∀ j v, ‖Ψ j v‖ ≤ C := by
    intro j v
    have := norm_integral_le_of_norm_le_const (μ := ν j)
      (f := fun x => fj M j (Function.update v j x)) (C := C)
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fj_nonneg M hM hNPT _ _)]
        exact fj_le M hM hNPT C hC j _)
    simpa using this
  have hpoint : ∀ j (v : ι → ℝ), variation (ν' j) (fun x => residualReal M (Function.update v j x))
      ≤ Ψ j (fun i => (v i).toNNReal) := by
    intro j v
    set v' : ι → ℝ≥0 := fun i => (v i).toNNReal
    have hfun : (fun x => residualReal M (Function.update v j x)) = residualSlice M v' j :=
      funext fun x => real_update M v j x
    rw [hfun, hν', variation_map _ _ measurable_coe_nnreal_real _
      (slice_continuous M hM v' j).measurable]
    have hb : ∃ C : ℝ, ∀ x ∈ Set.Ici (0 : ℝ), |residualSlice M v' j x| ≤ C := by
      refine ⟨C, fun x _ => ?_⟩
      rw [slice_eq, abs_of_nonneg (hres0 _)]
      exact hC _
    obtain ⟨h1, -⟩ := lemma_3_2 (ν j) (hreg j) (residualSlice M v' j) hb (h31.2.1 v' j)
      (slice_concave M h31.1 v' j) (h31.2.2.1 v' j)
    refine h1.trans (le_of_eq ?_)
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only [fj, Function.update_self, slice_update]
  have hstep3 : ∀ j, ∫ v, variation (ν' j) (fun x => residualReal M (Function.update v j x))
      ∂Measure.pi ν' ≤ ∫ v, fj M j v ∂Measure.pi ν := by
    intro j
    have hTN : Measurable (fun (v : ι → ℝ) (i : ι) => (v i).toNNReal) :=
      measurable_pi_lambda _ fun i => measurable_real_toNNReal.comp (measurable_pi_apply i)
    calc _ ≤ ∫ v, Ψ j (fun i => (v i).toNNReal) ∂Measure.pi ν' := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun v => variation_nonneg _ _)
          · exact Integrable.of_bound
              ((hΨmeas j).measurable.comp hTN).aestronglyMeasurable C
              (Eventually.of_forall fun v => hΨbound j _)
          · exact Eventually.of_forall fun v => hpoint j v
      _ = ∫ v, Ψ j v ∂Measure.pi ν := by
          rw [hpi, integral_map hcoeV.aemeasurable
            (f := fun w : ι → ℝ => Ψ j (fun i => (w i).toNNReal))
            ((hΨmeas j).measurable.comp hTN).aestronglyMeasurable]
          congr 1
          funext v
          congr 1
          funext i
          simp
      _ = ∫ v, fj M j v ∂Measure.pi ν := by
          have hmp := mp_update ν j
          have hI : Integrable (fun p : (ι → ℝ≥0) × ℝ≥0 => fj M j (Function.update p.1 j p.2))
              ((Measure.pi ν).prod (ν j)) :=
            Integrable.of_bound (hfjT j).aestronglyMeasurable C
              (Eventually.of_forall fun p => by
                rw [Real.norm_eq_abs, abs_of_nonneg (fj_nonneg M hM hNPT _ _)]
                exact fj_le M hM hNPT C hC j _)
          conv_rhs => rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable
            (fj_measurable M hM hNPT j).aestronglyMeasurable, integral_prod _ hI]
  have hfjint : ∀ j, Integrable (fj M j) (Measure.pi ν) := fun j =>
    Integrable.of_bound (fj_measurable M hM hNPT j).aestronglyMeasurable C
      (Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_nonneg (fj_nonneg M hM hNPT _ _)]
        exact fj_le M hM hNPT C hC j _)
  have hunmeas : Measurable (unallocated M) := by
    have : unallocated M = fun v => residual M v - M.s v := by
      funext v; rw [residual_eq]; ring
    rw [this]
    exact (residual_continuous M hM).measurable.sub hM.2.2.2
  have hunint : Integrable (unallocated M) (Measure.pi ν) :=
    Integrable.of_bound hunmeas.aestronglyMeasurable C (Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (unallocated_nonneg M hM v)]
      have := residual_eq M v
      linarith [hNPT v, hC v])
  rw [hstep1]
  refine hstep2.trans ?_
  calc ∑ j, ∫ v, variation (ν' j) (fun x => residualReal M (Function.update v j x)) ∂Measure.pi ν'
      ≤ ∑ j, ∫ v, fj M j v ∂Measure.pi ν := Finset.sum_le_sum fun j _ => hstep3 j
    _ = ∫ v, ∑ j, fj M j v ∂Measure.pi ν := (integral_finsetSum _ fun j _ => hfjint j).symm
    _ ≤ ∫ v, unallocated M v ∂Measure.pi ν := by
        apply integral_mono (integrable_finsetSum _ fun j _ => hfjint j) hunint
        intro v
        exact sum_fj_le M hM hNPT v
