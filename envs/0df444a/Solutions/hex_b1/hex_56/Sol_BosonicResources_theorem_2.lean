-- Prove2me | solution 1 for BosonicResources.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T19:04:25.172952+00:00
-- url     : https://prove2.me/submissions/e340f26b-4485-4cbf-ba34-5baa4c5a8368

import Mathlib
import Theorems.hex_6a.hex_51.Thm_BosonicResources_multivariateGaussian_density
import Definitions.hex_27.hex_8c.Def_QAlgorithms_Papers_Independent_Dependency50_P39
import Definitions.hex_5f.hex_03.Def_BosonicResources_fockWigner
import Definitions.hex_c1.hex_1b.Def_BosonicLearn_coherentVector
import Definitions.hex_6a.hex_27.Def_BosonicResources_IsClassical
import Theorems.hex_c1.hex_a8.Thm_BosonicLearn_isDensity_of_posSemidef
import Definitions.hex_71.hex_38.Def_WildeQIT_Schumacher_tensorPow
import Theorems.hex_ef.hex_96.Thm_BosonicLearn_state_ext_characteristic
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Theorems.hex_2f.hex_97.Thm_BosonicLearn_displacementMatrix_prod_mul
import Theorems.hex_c6.hex_fc.Thm_BosonicLearn_displacementMatrix_unitary
import Theorems.hex_66.hex_8b.Thm_BosonicLearn_gaussianAt_of_characteristic
import Theorems.hex_e5.hex_ad.Thm_BosonicLearn_vacuum_isGaussianState
import Theorems.hex_ac.hex_c3.Thm_BosonicLearn_effect_matrix_operator
import Theorems.hex_9b.hex_a7.Thm_BosonicLearn_isDensity_prod
import Theorems.hex_dc.hex_78.Thm_BosonicLearn_isDensity_reindex
import Theorems.hex_01.hex_68.Thm_BosonicLearn_eq_207
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_49.hex_91.Thm_BosonicLearn_passive_gaussian_fugacity
import Theorems.hex_0f.hex_fe.Thm_BosonicLearn_fugacity_isGaussianState
import Theorems.hex_33.hex_75.Thm_StatisticalLearning_iid_packing_kl_converse
import Theorems.hex_db.hex_f0.Thm_BosonicResources_passive_wigner_packing
import Definitions.hex_b6.hex_c7.Def_BosonicLearn_collectiveSuccess
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle

section
open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal RealInnerProductSpace Matrix
noncomputable section
namespace GaussianTranslate

/-- A finite measure is determined by all its finite real Laplace transforms. -/
private theorem ext_of_laplace {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hfinite : ∀ L : X →L[ℝ] ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂P ≠ ∞)
    (heq : ∀ L : X →L[ℝ] ℝ, (∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂P) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂Q) : P = Q := by
  apply Measure.ext_of_charFunDual
  funext L
  rw [charFunDual_eq_charFun_map_one (μ := P) L, charFunDual_eq_charFun_map_one (μ := Q) L]
  suffices P.map L = Q.map L by rw [this]
  have hmgf : mgf L P = mgf L Q := by
    funext t; unfold mgf
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
      integral_eq_lintegral_of_nonneg_ae (μ := Q) (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop)]
    exact congrArg ENNReal.toReal (heq (t • L))
  have hset : integrableExpSet L P = univ := by
    apply Set.eq_univ_of_forall; intro t
    change Integrable (fun x => Real.exp (t * L x)) P
    refine ⟨by fun_prop, ?_⟩
    change (∫⁻ x, ‖Real.exp (t * L x)‖ₑ ∂P) < ∞
    simpa only [Real.enorm_eq_ofReal (Real.exp_pos _).le, _root_.smul_apply, smul_eq_mul] using (hfinite (t • L)).lt_top
  apply Measure.ext_of_complexMGF_eq L.continuous.aemeasurable L.continuous.aemeasurable
  funext z
  apply eqOn_complexMGF_of_mgf hmgf
  simp [hset]

/-- For an exponential family containing every linear tilt of its base probability measure,
normalization under every tilt identifies a nonnegative measurable weight almost everywhere. -/
private theorem normalized_weight {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (f : X → ℝ≥0∞) (hf : Measurable f)
    (h0 : ∫⁻ x, f x ∂P = 1)
    (htilt : ∀ L : X →L[ℝ] ℝ, ∃ c : ℝ, 0 < c ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (L x)) ∂P) = ENNReal.ofReal c ∧
      (∫⁻ x, f x * ENNReal.ofReal (Real.exp (L x)) ∂P) = ENNReal.ofReal c) :
    f =ᵐ[P] (fun _ => 1) := by
  let Q := P.withDensity f
  have hP : IsProbabilityMeasure Q := ⟨by simp [Q, withDensity_apply, h0]⟩
  have heq := ext_of_laplace P Q (fun L => by obtain ⟨c,-,h,-⟩ := htilt L; rw [h]; exact ENNReal.ofReal_ne_top)
    (fun L => by
      obtain ⟨c,-,h1,h2⟩ := htilt L
      rw [h1, ← h2, show Q = P.withDensity f from rfl, lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
      rfl)
  apply (withDensity_eq_iff hf.aemeasurable measurable_const.aemeasurable (by rw [h0]; exact ENNReal.one_ne_top)).mp
  change P.withDensity f = P.withDensity 1
  rw [withDensity_one]; exact heq.symm


private theorem pi_with_density {ι A : Type} [Fintype ι] [MeasurableSpace A]
    (P Q : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (w : ι → A → ℝ≥0∞) (hw : ∀ i, Measurable (w i)) (hq : ∀ i, Q i = (P i).withDensity (w i)) :
    Measure.pi Q = (Measure.pi P).withDensity (fun x => ∏ i, w i (x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  let g (i : ι) := (s i).indicator (w i)
  have hg (i : ι) : Measurable (g i) := (hw i).indicator (hs i)
  have heq (x : ι → A) : (Set.pi univ s).indicator (fun x => ∏ i, w i (x i)) x = ∏ i, g i (x i) := by
    by_cases h : x ∈ Set.pi univ s
    · rw [indicator_of_mem h]; exact Finset.prod_congr rfl (fun i hi => (indicator_of_mem (h i (mem_univ _)) _).symm)
    · rw [indicator_of_notMem h]
      have h' : ¬ ∀ i, x i ∈ s i := fun H => h (fun i _ => H i)
      obtain ⟨i,hi⟩ := not_forall.mp h'
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  simp_rw [heq]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.pi P) Finset.univ (fun (i : ι) (x : ι → A) => g i (x i))
    (iIndepFun_pi (μ := P) (X := g) (fun i => (hg i).aemeasurable)) (fun i => (hg i).comp (measurable_pi_apply i))]
  apply Finset.prod_congr rfl; intro i _
  calc
    _ = ∫⁻ y, g i y ∂P i := (measurePreserving_eval P i).lintegral_comp (hg i)
    _ = _ := by rw [hq, withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]


private abbrev iso {d : Type} [Fintype d] [DecidableEq d] (c : ℝ) (μ : EuclideanSpace ℝ d) :=
  multivariateGaussian μ (c • (1 : Matrix d d ℝ))

private lemma iso_dens {d : Type} [Fintype d] [DecidableEq d] (c : ℝ) (hc : 0 < c)
    (μ : EuclideanSpace ℝ d) :
    iso c μ = volume.withDensity (fun x => ENNReal.ofReal (
      1 / Real.sqrt ((2 * Real.pi)^Fintype.card d * (c • (1 : Matrix d d ℝ)).det) *
        Real.exp (-(1/2) * (c⁻¹ * ‖x-μ‖^2)))) := by
  have hs : (c • (1 : Matrix d d ℝ)).PosDef := Matrix.PosDef.one.smul hc
  rw [iso, BosonicResources.multivariateGaussian_density μ _ hs]
  congr 1; funext x
  have : Invertible c := invertibleOfNonzero hc.ne'
  rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 5
  change (WithLp.ofLp (x-μ)) ⬝ᵥ (WithLp.ofLp (x-μ)) = ‖x-μ‖^2
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using (real_inner_self_eq_norm_sq (x-μ))

private lemma gaussian_tilt {d : Type} [Fintype d] [DecidableEq d] (c : ℝ) (hc : 0 < c)
    (L : EuclideanSpace ℝ d →L[ℝ] ℝ) : ∃ (μ : EuclideanSpace ℝ d) (a : ℝ),
    iso c μ = (iso c 0).withDensity (fun x => ENNReal.ofReal (Real.exp (L x - a))) := by
  let v := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ d)).symm L
  have hL (x : EuclideanSpace ℝ d) : inner ℝ v x = L x := by
    rw [← InnerProductSpace.toDual_apply_apply]; simp [v]
  refine ⟨c • v, c/2 * ‖v‖^2, ?_⟩
  rw [iso_dens c hc _, iso_dens c hc 0, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
  congr 1; funext x
  simp only [Pi.mul_apply, sub_zero]
  rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
  congr 3
  rw [norm_sub_sq_real, real_inner_smul_right, show inner ℝ x v = L x from (real_inner_comm v x).trans (hL x), norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  field_simp [hc.ne']; ring

/-- The product of isotropic Gaussians has every continuous linear exponential tilt in
its independent location family, including on an empty product. -/
private lemma pi_iso_tilt {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d] (c : ℝ) (hc : 0<c)
    (L : (ι → EuclideanSpace ℝ d) →L[ℝ] ℝ) : ∃ (μ : ι → EuclideanSpace ℝ d) (a : ℝ),
    Measure.pi (fun i => iso c (μ i)) =
      (Measure.pi (fun _ : ι => iso c (0 : EuclideanSpace ℝ d))).withDensity (fun x => ENNReal.ofReal (Real.exp (L x - a))) := by
  classical
  let V (i : ι) := L.comp (ContinuousLinearMap.single ℝ (fun _ : ι => EuclideanSpace ℝ d) i)
  choose μ a ha using fun i => gaussian_tilt c hc (V i)
  refine ⟨μ, ∑ i, a i, ?_⟩
  rw [pi_with_density _ _ _ (fun i => show Measurable (fun x => ENNReal.ofReal (Real.exp (V i x - a i))) by fun_prop) ha]
  congr 1; funext x
  have hx : L x = ∑ i, V i (x i) := by
    calc L x = L (∑ i, Pi.single i (x i)) := congrArg L (Finset.univ_sum_single x).symm
         _ = _ := by rw [map_sum]; rfl
  rw [hx, ← Finset.sum_sub_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (by intros; positivity)]


/-- A measurable nonnegative weight integrating to one for every translated product
of isotropic Gaussian laws is one almost everywhere under their centered product. -/
theorem product_gaussian_normalization {ι d : Type} [Fintype ι] [Fintype d] [DecidableEq d]
    (c : ℝ) (hc : 0<c) (f : (ι → EuclideanSpace ℝ d) → ℝ≥0∞) (hf : Measurable f)
    (hn : ∀ μ : ι → EuclideanSpace ℝ d,
      ∫⁻ x, f x ∂Measure.pi (fun i => multivariateGaussian (μ i) (c • (1 : Matrix d d ℝ))) = 1) :
    f =ᵐ[Measure.pi (fun _ : ι => multivariateGaussian (0 : EuclideanSpace ℝ d) (c • (1 : Matrix d d ℝ)))] (fun _ => 1) := by
  let P := Measure.pi (fun _ : ι => iso c (0 : EuclideanSpace ℝ d))
  apply normalized_weight P f hf (hn 0)
  intro L
  obtain ⟨μ, a, hμ⟩ := pi_iso_tilt c hc L
  let w (x : ι → EuclideanSpace ℝ d) := ENNReal.ofReal (Real.exp (L x - a))
  have hw : Measurable w := by unfold w; fun_prop
  have hz : (∫⁻ x, w x ∂P) = 1 := by
    have h := congrArg (fun m : Measure (ι → EuclideanSpace ℝ d) => m univ) hμ
    simpa [P,w,withDensity_apply] using h.symm
  have hn' := hn μ
  change (∫⁻ x, f x ∂Measure.pi (fun i => iso c (μ i))) = 1 at hn'
  rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hw hf] at hn'
  have he (x : ι → EuclideanSpace ℝ d) : ENNReal.ofReal (Real.exp (L x)) = ENNReal.ofReal (Real.exp a) * w x := by
    dsimp [w]; rw [← ENNReal.ofReal_mul (Real.exp_pos a).le, ← Real.exp_add]; congr 2; ring
  refine ⟨Real.exp a, Real.exp_pos _, ?_, ?_⟩
  · simp_rw [he]; rw [lintegral_const_mul _ hw, hz, mul_one]
  · simp_rw [he]
    have eq (x) : f x * (ENNReal.ofReal (Real.exp a) * w x) = ENNReal.ofReal (Real.exp a) * (w x * f x) := by ring
    simp_rw [eq]; rw [lintegral_const_mul (f := fun x => w x * f x) _ (hw.mul hf)]
    change (∫⁻ x, w x * f x ∂P) = 1 at hn'
    rw [hn', mul_one]

/-- Absolute continuity passes to the finite product of probability laws. -/
theorem pi_gaussian_domination {ι A : Type} [Fintype ι] [MeasurableSpace A]
    (P Q : ι → Measure A) [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)]
    (hac : ∀ i, Q i ≪ P i) : Measure.pi Q ≪ Measure.pi P := by
  have hq (i : ι) : Q i = (P i).withDensity ((Q i).rnDeriv (P i)) := (Measure.withDensity_rnDeriv_eq (Q i) (P i) (hac i)).symm
  rw [pi_with_density P Q _ (fun i => Measure.measurable_rnDeriv _ _) hq]
  exact withDensity_absolutelyContinuous _ _

end GaussianTranslate
end
end

section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

namespace GaussianTranslate

/-- Finite nonnegative weights that sum to one under a dominating measure give a
single Markov kernel for all experiments absolutely continuous with respect to it. -/
theorem correct_finite_weights {X ι : Type} [MeasurableSpace X] [Fintype ι] [Nonempty ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure X) (w : ι → X → ℝ≥0∞)
    (hw : ∀ i, Measurable (w i)) (hs : ∀ᵐ x ∂P, ∑ i, w i x = 1) :
    ∃ K : Kernel X ι, IsMarkovKernel K ∧ ∀ Q : Measure X, Q ≪ P → ∀ i : ι,
      (Q.bind K) {i} = ∫⁻ x, w i x ∂Q := by
  classical
  let i₀ : ι := Classical.choice ‹Nonempty ι›
  let v (x : X) (i : ι) := if ∑ j, w j x = 1 then w i x else if i = i₀ then 1 else 0
  have hm : MeasurableSet {x | ∑ i, w i x = 1} := measurableSet_eq_fun (Finset.measurable_fun_sum _ (fun i _ => hw i)) measurable_const
  have hv (i : ι) : Measurable (fun x => v x i) := Measurable.ite hm (hw i) measurable_const
  have hsum (x : X) : ∑ i, v x i = 1 := by by_cases hx : ∑ i, w i x = 1 <;> simp [v, hx]
  let K : Kernel X ι :=
    { toFun := fun x => (Measure.count : Measure ι).withDensity (v x)
      measurable' := by
        apply Measure.measurable_of_measurable_coe; intro s hS
        simp_rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_count, tsum_fintype]
        apply Finset.measurable_fun_sum; intro i _; by_cases hi : i ∈ s <;> simp only [Set.indicator, hi, if_true, if_false]
        · exact hv i
        · exact measurable_const }
  have hmass (x : X) : K x univ = 1 := by
    change (Measure.count.withDensity (v x)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count, tsum_fintype, hsum]
  have hK : IsMarkovKernel K := ⟨fun x => ⟨hmass x⟩⟩
  refine ⟨K, hK, ?_⟩; intro Q hQ i
  rw [Measure.bind_apply (measurableSet_singleton i) K.measurable.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hQ hs] with x hx
  change (Measure.count.withDensity (v x)) {i} = w i x
  simp [withDensity_apply, v, hx]

end GaussianTranslate
end
end

section
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)

namespace WignerFinite
noncomputable section

/-! ### The unnormalised two-variable matrix element -/

/-- `E2 x y m n = ∑_{j ≤ min m n} x^(m-j) y^(n-j) / (j! (m-j)! (n-j)!)`; the displacement matrix is
`e^{-|z|²/2} √(m! n!) · E2 z (-z̄) m n`. -/
private def E2 (x y : ℂ) (m n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (min m n + 1),
    x ^ (m - j) * y ^ (n - j) /
      ((Nat.factorial j : ℂ) * (Nat.factorial (m - j) : ℂ) * (Nat.factorial (n - j) : ℂ))

/-- The summand of `E2`, extended by zero outside `j ≤ min m n`. -/
private def T2 (x y : ℂ) (m n j : ℕ) : ℂ :=
  if j ≤ m ∧ j ≤ n then
    x ^ (m - j) * y ^ (n - j) /
      ((Nat.factorial j : ℂ) * (Nat.factorial (m - j) : ℂ) * (Nat.factorial (n - j) : ℂ))
  else 0

private lemma E2_eq_sum_T2 (x y : ℂ) (m n N : ℕ) (hN : min m n + 1 ≤ N) :
    E2 x y m n = ∑ j ∈ Finset.range N, T2 x y m n j := by
  calc E2 x y m n = ∑ j ∈ Finset.range (min m n + 1), T2 x y m n j := by
        unfold E2
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj' : j ≤ min m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [T2, if_pos ⟨le_trans hj' (min_le_left _ _), le_trans hj' (min_le_right _ _)⟩]
    _ = ∑ j ∈ Finset.range N, T2 x y m n j := by
        refine Finset.sum_subset (Finset.range_subset_range.mpr hN) fun j _ hj => ?_
        have hneg : ¬ (j ≤ m ∧ j ≤ n) := by
          rintro ⟨h1, h2⟩
          exact hj (Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min h1 h2)))
        rw [T2, if_neg hneg]

private lemma T2_succ (x y : ℂ) (m k j : ℕ) :
    ((m : ℂ) + 1) * T2 x y (m + 1) (k + 1) (j + 1) =
      T2 x y m k j + x * T2 x y m (k + 1) (j + 1) := by
  unfold T2
  by_cases hjk : j ≤ k
  · rcases lt_trichotomy j m with h | h | h
    · obtain ⟨d, rfl⟩ : ∃ d, m = j + 1 + d := ⟨m - (j + 1), by omega⟩
      obtain ⟨e, rfl⟩ : ∃ e, k = j + e := ⟨k - j, by omega⟩
      have h1 : j + 1 + d + 1 - (j + 1) = d + 1 := by omega
      have h2 : j + e + 1 - (j + 1) = e := by omega
      have h3 : j + 1 + d - j = d + 1 := by omega
      have h4 : j + e - j = e := by omega
      have h5 : j + 1 + d - (j + 1) = d := by omega
      rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩,
        h1, h2, h3, h4, h5]
      simp only [Nat.factorial_succ]
      push_cast
      have f1 : ((j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f2 : ((d.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f3 : ((e.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f4 : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
      have f5 : ((d : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero d
      field_simp
      ring
    · subst h
      obtain ⟨e, rfl⟩ : ∃ e, k = j + e := ⟨k - j, by omega⟩
      have h1 : j + 1 - (j + 1) = 0 := by omega
      have h2 : j + e + 1 - (j + 1) = e := by omega
      have h3 : j - j = 0 := by omega
      have h4 : j + e - j = e := by omega
      rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩, if_neg (by omega),
        h1, h2, h3, h4]
      simp only [Nat.factorial_succ, Nat.factorial_zero]
      push_cast
      have f1 : ((j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f3 : ((e.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f4 : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
      field_simp
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp

private lemma T2_zero_succ (x y : ℂ) (m k : ℕ) :
    ((m : ℂ) + 1) * T2 x y (m + 1) (k + 1) 0 = x * T2 x y m (k + 1) 0 := by
  unfold T2
  rw [if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
  simp only [Nat.sub_zero, Nat.factorial_succ, Nat.factorial_zero]
  push_cast
  have f1 : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f3 : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f4 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  have f5 : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  field_simp
  ring

/-- Row recursion, `k ≥ 1`. -/
private lemma E2_row_succ (x y : ℂ) (m k : ℕ) :
    ((m : ℂ) + 1) * E2 x y (m + 1) (k + 1) = E2 x y m k + x * E2 x y m (k + 1) := by
  have e1 := E2_eq_sum_T2 x y (m + 1) (k + 1) (m + k + 2 + 1) (by omega)
  have e2 := E2_eq_sum_T2 x y m k (m + k + 2) (by omega)
  have e3 := E2_eq_sum_T2 x y m (k + 1) (m + k + 2 + 1) (by omega)
  rw [Finset.sum_range_succ'] at e1 e3
  rw [e1, e2, e3, mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, T2_zero_succ, ← add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => T2_succ x y m k j

private lemma E2_zero_right (x y : ℂ) (m : ℕ) : E2 x y m 0 = x ^ m / (m.factorial : ℂ) := by
  simp [E2]

private lemma E2_zero_left (x y : ℂ) (n : ℕ) : E2 x y 0 n = y ^ n / (n.factorial : ℂ) := by
  simp [E2]

/-- Row recursion, `k = 0`. -/
private lemma E2_row_zero (x y : ℂ) (m : ℕ) :
    ((m : ℂ) + 1) * E2 x y (m + 1) 0 = x * E2 x y m 0 := by
  rw [E2_zero_right, E2_zero_right, Nat.factorial_succ]
  push_cast
  have f1 : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have f4 : ((m : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
  field_simp
  ring

private lemma E2_symm (x y : ℂ) (m n : ℕ) : E2 x y m n = E2 y x n m := by
  unfold E2
  rw [min_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma E2_col_succ (x y : ℂ) (k n : ℕ) :
    ((n : ℂ) + 1) * E2 x y (k + 1) (n + 1) = E2 x y k n + y * E2 x y (k + 1) n := by
  rw [E2_symm x y (k + 1) (n + 1), E2_symm x y k n, E2_symm x y (k + 1) n]
  exact E2_row_succ y x n k

/-! ### Absolutely convergent series -/

private def AHS (f : ℕ → ℂ) (v : ℂ) : Prop := Summable (fun k => ‖f k‖) ∧ HasSum f v

private lemma AHS_add {f g : ℕ → ℂ} {v w : ℂ} (hf : AHS f v) (hg : AHS g w) :
    AHS (fun k => f k + g k) (v + w) :=
  ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (hf.1.add hg.1),
    hf.2.add hg.2⟩

private lemma AHS_const_mul {f : ℕ → ℂ} {v : ℂ} (c : ℂ) (hf : AHS f v) :
    AHS (fun k => c * f k) (c * v) :=
  ⟨by simpa [norm_mul] using hf.1.mul_left ‖c‖, hf.2.mul_left c⟩

private lemma AHS_shift {f : ℕ → ℂ} {v : ℂ} (hf : AHS f v) :
    AHS (fun k => f (k + 1)) (v - f 0) :=
  ⟨(summable_nat_add_iff 1 (f := fun k => ‖f k‖)).mpr hf.1, by
    have := (hasSum_nat_add_iff' 1).mpr hf.2
    simpa using this⟩

private lemma AHS_of_succ {f : ℕ → ℂ} {v : ℂ} (hf : AHS (fun k => f (k + 1)) v) :
    AHS f (f 0 + v) :=
  ⟨(summable_nat_add_iff 1 (f := fun k => ‖f k‖)).mp hf.1, hf.2.zero_add⟩

/-- The induction step used twice below: a series whose shifted `c`-multiple is known. -/
private lemma AHS_step {g f : ℕ → ℂ} {v w c : ℂ} (hc : c ≠ 0) (hf : AHS f v)
    (hfun : ∀ k, c * g (k + 1) = f k) (hval : c * g 0 + v = c * w) : AHS g w := by
  have h1 : AHS (fun k => c * g (k + 1)) v := by
    have : (fun k => c * g (k + 1)) = f := funext hfun
    rw [this]; exact hf
  have h2 : AHS (fun k => c * g k) (c * g 0 + v) := AHS_of_succ (f := fun k => c * g k) h1
  have h3 : AHS (fun k => c⁻¹ * (c * g k)) (c⁻¹ * (c * g 0 + v)) := AHS_const_mul c⁻¹ h2
  have e1 : (fun k => c⁻¹ * (c * g k)) = g := funext fun k => inv_mul_cancel_left₀ hc _
  have e2 : c⁻¹ * (c * g 0 + v) = w := by rw [hval, inv_mul_cancel_left₀ hc]
  rw [e1, e2] at h3
  exact h3

/-! ### Column generating function -/

private lemma E2_genfun (x y s : ℂ) (n : ℕ) :
    AHS (fun k => s ^ k * E2 x y k n)
      (Complex.exp (x * s) * (s + y) ^ n / (n.factorial : ℂ)) := by
  induction n with
  | zero =>
    have h1 : (fun k => s ^ k * E2 x y k 0) = fun k => (x * s) ^ k / (k.factorial : ℂ) := by
      funext k
      rw [E2_zero_right, mul_pow]
      ring
    rw [h1]
    refine ⟨NormedSpace.norm_expSeries_div_summable (x * s), ?_⟩
    have := NormedSpace.expSeries_div_hasSum_exp (x * s)
    rw [← Complex.exp_eq_exp_ℂ] at this
    simpa using this
  | succ n ih =>
    have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hstep := AHS_add (AHS_const_mul s ih) (AHS_const_mul y (AHS_shift ih))
    refine AHS_step (c := (n : ℂ) + 1) hn hstep (fun k => ?_) ?_
    · have r := E2_col_succ x y k n
      show ((n : ℂ) + 1) * (s ^ (k + 1) * E2 x y (k + 1) (n + 1)) =
        s * (s ^ k * E2 x y k n) + y * (s ^ (k + 1) * E2 x y (k + 1) n)
      linear_combination s ^ (k + 1) * r
    · show ((n : ℂ) + 1) * (s ^ 0 * E2 x y 0 (n + 1)) +
        (s * (Complex.exp (x * s) * (s + y) ^ n / (n.factorial : ℂ)) +
          y * (Complex.exp (x * s) * (s + y) ^ n / (n.factorial : ℂ) - s ^ 0 * E2 x y 0 n)) =
        ((n : ℂ) + 1) * (Complex.exp (x * s) * (s + y) ^ (n + 1) / ((n + 1).factorial : ℂ))
      rw [E2_zero_left, E2_zero_left, Nat.factorial_succ]
      push_cast
      have f1 : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
      ring

private lemma disp_eq (z : ℂ) (m n : ℕ) :
    displacementMatrix z m n =
      ((Real.exp (-Complex.normSq z / 2) *
        Real.sqrt ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) : ℝ) : ℂ) *
        E2 z (-star z) m n := rfl

private def eReal (x y : ℝ) (m n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min m n + 1), x^(m-j) * y^(n-j) /
    ((j.factorial : ℝ) * ((m-j).factorial : ℝ) * ((n-j).factorial : ℝ))

private lemma eReal_cast (x y : ℝ) (m n : ℕ) : (eReal x y m n : ℂ) = E2 x y m n := by
  unfold eReal E2
  push_cast
  rfl

private lemma eReal_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (m n : ℕ) :
    0 ≤ eReal x y m n := Finset.sum_nonneg fun j _ => by positivity

private lemma eNorm (x y : ℂ) (m n : ℕ) :
    ‖E2 x y m n‖ ≤ eReal ‖x‖ ‖y‖ m n := by
  refine (norm_sum_le _ _).trans ?_
  simp [eReal, norm_pow]

private lemma rexp_hasSum (x : ℝ) : HasSum (fun k : ℕ => x^k / (k.factorial : ℝ)) (Real.exp x) := by
  simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma cexp_hasSum (x : ℂ) : HasSum (fun k : ℕ => x^k / (k.factorial : ℂ)) (Complex.exp x) := by
  simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp x

private lemma eReal_row (x y s : ℝ) (n : ℕ) :
    HasSum (fun k => s^k * eReal x y k n) (Real.exp (x*s) * (s+y)^n / (n.factorial : ℝ)) := by
  have h := (E2_genfun (x:ℂ) y s n).2
  have h' : HasSum (fun k : ℕ => ((s^k * eReal x y k n : ℝ) : ℂ))
      ((Real.exp (x*s) * (s+y)^n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    push_cast
    simpa only [eReal_cast, Complex.ofReal_exp, Complex.ofReal_mul] using h
  exact_mod_cast h'

private lemma eMajor (x y s t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasSum (fun p : ℕ × ℕ => t^p.1 * (s^p.2 * eReal x y p.2 p.1))
      (Real.exp (x*s + t*(s+y))) := by
  let g (i j : ℕ) := t^i * (s^j * eReal x y j i)
  have hi (i : ℕ) : HasSum (g i) (t^i * (Real.exp (x*s) * (s+y)^i / (i.factorial : ℝ))) :=
    (eReal_row x y s i).mul_left _
  have hout : HasSum (fun i : ℕ => t^i * (Real.exp (x*s) * (s+y)^i / (i.factorial : ℝ)))
      (Real.exp (x*s + t*(s+y))) := by
    rw [Real.exp_add]
    refine ((rexp_hasSum (t*(s+y))).mul_left (Real.exp (x*s))).congr_fun fun i => ?_
    rw [mul_pow]
    ring
  have hnon : ∀ p : ℕ × ℕ, 0 ≤ g p.1 p.2 := fun p =>
    mul_nonneg (pow_nonneg ht _) (mul_nonneg (pow_nonneg hs _) (eReal_nonneg hx hy _ _))
  have habs := (summable_prod_of_nonneg hnon).2 ⟨fun i => (hi i).summable, by
    simpa only [(hi _).tsum_eq] using hout.summable⟩
  have hsum := habs.hasSum
  rw [habs.tsum_prod] at hsum
  simp only [(hi _).tsum_eq, hout.tsum_eq] at hsum
  exact hsum

private lemma eGen (x y s t : ℂ) :
    HasSum (fun p : ℕ × ℕ => t^p.1 * (s^p.2 * E2 x y p.2 p.1))
      (Complex.exp (x*s + t*(s+y))) ∧
    Summable (fun p : ℕ × ℕ => ‖t^p.1 * (s^p.2 * E2 x y p.2 p.1)‖) ∧
    (∑' p : ℕ × ℕ, ‖t^p.1 * (s^p.2 * E2 x y p.2 p.1)‖) ≤
      Real.exp (‖x‖*‖s‖ + ‖t‖*(‖s‖+‖y‖)) := by
  let f (i j : ℕ) := t^i * (s^j * E2 x y j i)
  have hmaj := eMajor ‖x‖ ‖y‖ ‖s‖ ‖t‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  have hp (p : ℕ × ℕ) : ‖f p.1 p.2‖ ≤ ‖t‖^p.1 * (‖s‖^p.2 * eReal ‖x‖ ‖y‖ p.2 p.1) := by
    simp only [f, norm_mul, norm_pow]
    gcongr
    exact eNorm _ _ _ _
  have hn := Summable.of_nonneg_of_le (fun (p : ℕ × ℕ) => norm_nonneg (f p.1 p.2)) hp hmaj.summable
  refine ⟨?_, hn, (hn.tsum_le_tsum hp hmaj.summable).trans_eq hmaj.tsum_eq⟩
  have hf := hn.of_norm
  have hi (i : ℕ) : HasSum (f i) (t^i * (Complex.exp (x*s) * (s+y)^i / (i.factorial : ℂ))) :=
    ((E2_genfun x y s i).2).mul_left _
  have hout : HasSum (fun i : ℕ => t^i * (Complex.exp (x*s) * (s+y)^i / (i.factorial : ℂ)))
      (Complex.exp (x*s + t*(s+y))) := by
    rw [Complex.exp_add]
    refine ((cexp_hasSum (t*(s+y))).mul_left (Complex.exp (x*s))).congr_fun fun i => ?_
    rw [mul_pow]
    ring
  have hsum := hf.hasSum
  rw [hf.tsum_prod] at hsum
  simp only [(hi _).tsum_eq, hout.tsum_eq] at hsum
  exact hsum

def amplitude (a : ℂ) (i : ℕ) : ℂ :=
  ((Real.exp (-Complex.normSq a / 2) : ℝ) : ℂ) * a^i / (Real.sqrt (i.factorial : ℝ) : ℂ)

def oneModeWignerTerm (a z : ℂ) (p : ℕ × ℕ) : ℂ :=
  amplitude a p.1 * star (amplitude a p.2) * ((-1 : ℂ)^p.1 * displacementMatrix z p.2 p.1)

private lemma normalized_term (a z : ℂ) (i j : ℕ) :
    oneModeWignerTerm a z (i,j) =
      (Real.exp (-Complex.normSq a - Complex.normSq z / 2) : ℂ) *
      ((-a)^i * ((star a)^j * E2 z (-star z) j i)) := by
  have hi : (Real.sqrt (i.factorial:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < i.factorial)).ne'
  have hj : (Real.sqrt (j.factorial:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0:ℝ) < j.factorial)).ne'
  have he : Real.exp (-Complex.normSq a - Complex.normSq z/2) =
      Real.exp (-Complex.normSq a/2) * Real.exp (-Complex.normSq a/2) * Real.exp (-Complex.normSq z/2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  unfold oneModeWignerTerm amplitude
  rw [disp_eq, he]
  simp only [star_div₀, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  rw [show -a = (-1:ℂ)*a by ring, mul_pow]
  field_simp

/-- The coherent-state sum of the one-mode displaced parity kernel is a translated Gaussian.
The quantitative absolute bound is integrable in the phase-space argument. -/
theorem one_mode_pairing (a z : ℂ) :
    HasSum (oneModeWignerTerm a z) ((Real.exp (-Complex.normSq (z-2*a)/2) : ℝ) : ℂ) ∧
    Summable (fun p => ‖oneModeWignerTerm a z p‖) ∧
    (∑' p, ‖oneModeWignerTerm a z p‖) ≤
      Real.exp (4 * ‖a‖^2) * Real.exp (-‖z‖^2 / 4) := by
  let c := Real.exp (-Complex.normSq a - Complex.normSq z/2)
  let f (p : ℕ × ℕ) := (-a)^p.1 * ((star a)^p.2 * E2 z (-star z) p.2 p.1)
  have hterm : oneModeWignerTerm a z = fun p => (c : ℂ) * f p := by
    funext p; exact normalized_term _ _ p.1 p.2
  rw [hterm]
  obtain ⟨hgen, hsum, hmaj⟩ := eGen z (-star z) (star a) (-a)
  have hexp : (c:ℂ) * Complex.exp (z*star a + -a*(star a + -star z)) =
      (Real.exp (-Complex.normSq (z-2*a)/2) : ℂ) := by
    dsimp [c]
    rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [Complex.normSq_apply]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  refine ⟨hexp ▸ hgen.mul_left (c:ℂ), ?_, ?_⟩
  · simpa only [norm_mul, f] using hsum.mul_left ‖(c:ℂ)‖
  · simp only [norm_mul, tsum_mul_left]
    have hc0 : 0 ≤ c := (Real.exp_pos _).le
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]
    refine (mul_le_mul_of_nonneg_left hmaj hc0).trans ?_
    simp only [norm_star, norm_neg]
    dsimp [c]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_monotone
    rw [← Complex.sq_norm, ← Complex.sq_norm]
    nlinarith [sq_nonneg (2 * ‖a‖ - ‖z‖/2)]

end
end WignerFinite
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open scoped ENNReal
namespace WignerFinite
noncomputable section

/-- `PP ι α`: a product over the finite type `α` of absolutely convergent series over `ι` is an
absolutely convergent series over `α → ι`, with sum the product of the sums. -/
private def PP (ι : Type) (α : Type) [Fintype α] : Prop :=
  ∀ (f : α → ι → ℂ) (s : α → ℂ),
      (∀ i, Summable fun k => ‖f i k‖) → (∀ i, HasSum (f i) (s i)) →
      Summable (fun w : α → ι => ‖∏ i, f i (w i)‖) ∧
      HasSum (fun w : α → ι => ∏ i, f i (w i)) (∏ i, s i)

private lemma PP_equiv (ι : Type) (α β : Type) [Fintype α] [Fintype β] (e : α ≃ β)
    (ih : PP ι α) : PP ι β := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (e i)) (fun i => s (e i)) (fun i => hn (e i))
    (fun i => hs (e i))
  let E : (β → ι) ≃ (α → ι) := Equiv.arrowCongr e.symm (Equiv.refl ι)
  have hE : ∀ w : β → ι, ∏ i, f (e i) (E w i) = ∏ j, f j (w j) := by
    intro w
    exact Equiv.prod_comp e (fun j => f j (w j))
  have hsE : ∏ i, s (e i) = ∏ j, s j := Equiv.prod_comp e s
  refine ⟨?_, ?_⟩
  · have := (Equiv.summable_iff E).mpr h1
    have hfun : ((fun w : α → ι => ‖∏ i, f (e i) (w i)‖) ∘ E) =
        fun w : β → ι => ‖∏ j, f j (w j)‖ := by
      funext w
      show ‖∏ i, f (e i) (E w i)‖ = _
      rw [hE]
    rw [hfun] at this
    exact this
  · have := (Equiv.hasSum_iff E).mpr h2
    have hfun : ((fun w : α → ι => ∏ i, f (e i) (w i)) ∘ E) =
        fun w : β → ι => ∏ j, f j (w j) := by
      funext w
      show ∏ i, f (e i) (E w i) = _
      rw [hE]
    rw [hfun, hsE] at this
    exact this

private lemma PP_empty (ι : Type) : PP ι PEmpty := by
  intro f s _ _
  have h := hasSum_unique (fun w : PEmpty → ι => ∏ i, f i (w i))
  have hn := hasSum_unique (fun w : PEmpty → ι => ‖∏ i, f i (w i)‖)
  refine ⟨hn.summable, ?_⟩
  convert h using 1
  simp

private lemma PP_option (ι : Type) (α : Type) [Fintype α] (ih : PP ι α) : PP ι (Option α) := by
  intro f s hn hs
  obtain ⟨h1, h2⟩ := ih (fun i => f (some i)) (fun i => s (some i)) (fun i => hn (some i))
    (fun i => hs (some i))
  let E : (Option α → ι) ≃ ι × (α → ι) := Equiv.piOptionEquivProd (β := fun _ => ι)
  have hmulN : Summable fun x : ι × (α → ι) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖ :=
    Summable.mul_norm (f := f none) (g := fun w : α → ι => ∏ i, f (some i) (w i)) (hn none) h1
  have hmulS : Summable fun x : ι × (α → ι) => f none x.1 * ∏ i, f (some i) (x.2 i) :=
    hmulN.of_norm
  have hmul : HasSum (fun x : ι × (α → ι) => f none x.1 * ∏ i, f (some i) (x.2 i))
      (s none * ∏ i, s (some i)) :=
    HasSum.mul (f := f none) (g := fun w : α → ι => ∏ i, f (some i) (w i)) (hs none) h2 hmulS
  have hEw : ∀ w : Option α → ι, E w = (w none, fun i => w (some i)) := fun w => rfl
  refine ⟨?_, ?_⟩
  · have h3 := (Equiv.summable_iff E).mpr hmulN
    have hfun : ((fun x : ι × (α → ι) => ‖f none x.1 * ∏ i, f (some i) (x.2 i)‖) ∘ E) =
        fun w : Option α → ι => ‖∏ j, f j (w j)‖ := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun] at h3
    exact h3
  · have h3 := (Equiv.hasSum_iff E).mpr hmul
    have hfun : ((fun x : ι × (α → ι) => f none x.1 * ∏ i, f (some i) (x.2 i)) ∘ E) =
        fun w : Option α → ι => ∏ j, f j (w j) := by
      funext w
      rw [Function.comp_apply, hEw, Fintype.prod_option (fun j => f j (w j))]
    rw [hfun, ← Fintype.prod_option s] at h3
    exact h3

private lemma hasSum_pi_prod (ι : Type) (I : Type) [Fintype I] : PP ι I := by
  refine Fintype.induction_empty_option (P := fun (α : Type) [Fintype α] => PP ι α) ?_ ?_ ?_ I
  · intro α β _ e ih
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    exact PP_equiv ι α β e ih
  · exact PP_empty ι
  · intro α _ ih
    exact PP_option ι α ih

set_option maxHeartbeats 1000000 in
/-- Finite products retain both the value of the coherent series and the integrable
majorant for its absolute sum, with independent row and column multi-indices. -/
theorem product_pairing {I J : Type} [Fintype I] (f : I → J × J → ℂ) (v : I → ℂ)
    (b : I → ℝ)
    (h : ∀ i, HasSum (f i) (v i) ∧ Summable (fun p => ‖f i p‖) ∧
      (∑' p, ‖f i p‖) ≤ b i) :
    let F := fun p : (I → J) × (I → J) => ∏ i, f i (p.1 i, p.2 i)
    HasSum F (∏ i, v i) ∧ Summable (fun p => ‖F p‖) ∧ (∑' p, ‖F p‖) ≤ ∏ i, b i := by
  classical
  dsimp only
  let e := (Equiv.arrowProdEquivProdArrow I (fun _ => J) (fun _ => J)).symm
  obtain ⟨hn, hv⟩ := hasSum_pi_prod (J × J) I f v (fun i => (h i).2.1) (fun i => (h i).1)
  refine ⟨(Equiv.hasSum_iff e).mpr hv, (Equiv.summable_iff e).mpr hn, ?_⟩
  let w (i : I) := ∑' p, ‖f i p‖
  have hpos (i : I) : 0 ≤ w i := tsum_nonneg (fun p => norm_nonneg _)
  have hc (i : I) : HasSum (fun p => ((‖f i p‖ : ℝ) : ℂ)) (w i : ℂ) := by
    exact_mod_cast (h i).2.1.hasSum
  obtain ⟨_, hp⟩ := hasSum_pi_prod (J × J) I (fun i p => (‖f i p‖ : ℂ)) (fun i => (w i : ℂ))
    (fun i => by simpa using (h i).2.1) hc
  have hp' := (Equiv.hasSum_iff e).mpr hp
  have hr : HasSum (fun p : (I → J) × (I → J) => ‖∏ i, f i (p.1 i, p.2 i)‖) (∏ i, w i) := by
    have hh : HasSum (fun p : (I → J) × (I → J) => ((∏ i, ‖f i (p.1 i,p.2 i)‖ : ℝ) : ℂ))
        ((∏ i, w i : ℝ) : ℂ) := by
      push_cast
      exact hp'
    simp_rw [norm_prod]
    exact_mod_cast hh
  rw [hr.tsum_eq]
  exact Finset.prod_le_prod (fun i _ => hpos i) (fun i _ => (h i).2.2)

def modeAlpha (q p : ℝ) : ℂ := ((q:ℂ) + Complex.I * (p:ℂ)) / (Real.sqrt 2 : ℂ)
def modeZ (q p : ℝ) : ℂ := (Real.sqrt 2 : ℂ) * ((q:ℂ) + Complex.I * (p:ℂ))

private lemma alpha_norm (q p : ℝ) : Complex.normSq (modeAlpha q p) = (q^2+p^2)/2 := by
  rw [modeAlpha, map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private lemma z_norm (q p : ℝ) : ‖modeZ q p‖^2 = 2*(q^2+p^2) := by
  rw [Complex.sq_norm, modeZ, map_mul, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]

private lemma z_center (q p u v : ℝ) :
    Complex.normSq (modeZ q p - 2 * modeAlpha u v) = 2*((q-u)^2 + (p-v)^2) := by
  have hh : (2 : ℂ) / (Real.sqrt 2 : ℂ) = (Real.sqrt 2 : ℂ) := by
    exact_mod_cast (div_eq_iff (by positivity : Real.sqrt 2 ≠ 0)).mpr (Real.mul_self_sqrt (by norm_num)).symm
  have heq : modeZ q p - 2 * modeAlpha u v = modeZ (q-u) (p-v) := by
    unfold modeAlpha modeZ
    rw [show 2 * (((u:ℂ) + Complex.I * (v:ℂ))/(Real.sqrt 2 : ℂ)) =
      (2/(Real.sqrt 2:ℂ)) * ((u:ℂ) + Complex.I * (v:ℂ)) by ring, hh]
    push_cast
    ring
  rw [heq, ← Complex.sq_norm, z_norm]

def ampVec {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) := fun j : Fin n => modeAlpha (β (.inl j)) (β (.inr j))
def phaseVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) := fun j : Fin n => modeZ (x (.inl j)) (x (.inr j))

lemma coherent_prod {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) (u : Occupation (Fin n)) :
    coherentVector β u = ∏ j, amplitude (ampVec β j) (u j) := by
  unfold coherentVector
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ampVec, amplitude, alpha_norm, modeAlpha, div_pow]
  rw [show -((β (.inl j) ^ 2 + β (.inr j) ^ 2) / 2) / 2 =
    -(β (.inl j) ^ 2 + β (.inr j) ^ 2) / 4 by ring]
  ring

def singleTerm {n : ℕ} (β : Fin n ⊕ Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (p : Occupation (Fin n) × Occupation (Fin n)) :=
  coherentVector β p.1 * star (coherentVector β p.2) * fockWigner p.1 p.2 x

private lemma single_term_factor {n : ℕ} (β : Fin n ⊕ Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (p : Occupation (Fin n) × Occupation (Fin n)) :
    singleTerm β x p = ((1 / Real.pi^n : ℝ) : ℂ) *
      ∏ j, oneModeWignerTerm (ampVec β j) (phaseVec x j) (p.1 j, p.2 j) := by
  simp only [singleTerm, coherent_prod, fockWigner, star_prod, oneModeWignerTerm,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  dsimp only [phaseVec, modeZ]
  ring

private lemma coord_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ∑ j : Fin n, ((x (.inl j))^2 + (x (.inr j))^2) = ‖x‖^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Finset.sum_add_distrib]

def vacDensity {n : ℕ} (β : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  (1 / Real.pi ^ n) * Real.exp (-(‖x-β‖^2))

def envelope {n : ℕ} (β : EuclideanSpace ℝ (Fin n ⊕ Fin n)) (x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  ((1 / Real.pi ^ n) * Real.exp (2*‖β‖^2)) * Real.exp (-‖x‖^2 / 2)

theorem single_pairing {n : ℕ} (β x : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    HasSum (singleTerm (WithLp.ofLp β) x) (vacDensity β x : ℂ) ∧
    Summable (fun p => ‖singleTerm (WithLp.ofLp β) x p‖) ∧
    (∑' p, ‖singleTerm (WithLp.ofLp β) x p‖) ≤ envelope β x := by
  let a := ampVec (WithLp.ofLp β)
  let z := phaseVec x
  let F (p : Occupation (Fin n) × Occupation (Fin n)) :=
    ∏ j, oneModeWignerTerm (a j) (z j) (p.1 j, p.2 j)
  have hfun : singleTerm (WithLp.ofLp β) x = fun p => ((1/Real.pi^n:ℝ):ℂ) * F p :=
    funext (single_term_factor (WithLp.ofLp β) x)
  rw [hfun]
  have heq (j : Fin n) : -Complex.normSq (z j - 2*a j)/2 =
      -(((x-β) (.inl j))^2 + ((x-β) (.inr j))^2) := by
    dsimp only [z, a, phaseVec, ampVec]
    rw [z_center]
    change -(2 * ((x (.inl j) - β (.inl j))^2 + (x (.inr j) - β (.inr j))^2)) / 2 = _
    simp only [PiLp.sub_apply]; ring
  have hnA (j : Fin n) : 4 * ‖a j‖^2 = 2*((β (.inl j))^2 + (β (.inr j))^2) := by
    dsimp only [a, ampVec]
    rw [Complex.sq_norm, alpha_norm]
    ring
  have hnZ (j : Fin n) : -‖z j‖^2 / 4 = -((x (.inl j))^2 + (x (.inr j))^2) / 2 := by
    dsimp only [z, phaseVec]
    rw [z_norm]; ring
  obtain ⟨hs, hn, hb⟩ := product_pairing (fun j => oneModeWignerTerm (a j) (z j))
    (fun j => ((Real.exp (-Complex.normSq (z j-2*a j)/2):ℝ):ℂ))
    (fun j => Real.exp (4 * ‖a j‖^2) * Real.exp (-‖z j‖^2/4))
    (fun j => one_mode_pairing (a j) (z j))
  have hval : ∏ j, Real.exp (-Complex.normSq (z j - 2*a j)/2) = Real.exp (-‖x-β‖^2) := by
    simp only [heq, ← Real.exp_sum, Finset.sum_neg_distrib, coord_norm]
  have hc : 0 ≤ (1/Real.pi^n : ℝ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold vacDensity
    rw [Complex.ofReal_mul, ← hval, Complex.ofReal_prod]
    exact hs.mul_left _
  · simpa only [norm_mul, F] using hn.mul_left ‖((1/Real.pi^n : ℝ) : ℂ)‖
  · simp only [norm_mul, tsum_mul_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left hb hc).trans_eq ?_
    rw [Finset.prod_mul_distrib]
    simp only [hnA, hnZ, ← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_neg_distrib, coord_norm, envelope]
    ring

end
end WignerFinite
end

section
open WignerFinite BosonicResources BosonicLearn MeasureTheory ProbabilityTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open scoped ENNReal
namespace WignerFinite
noncomputable section

abbrev Phase (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)
abbrev Copies (n N : ℕ) := Fin N → Occupation (Fin n)

def coherentTensor {n N : ℕ} (β : Fin N → Phase n) (u v : Copies n N) : ℂ :=
  ∏ i, coherentVector (WithLp.ofLp (β i)) (u i) * star (coherentVector (WithLp.ofLp (β i)) (v i))

def tensorTerm {n N : ℕ} (β x : Fin N → Phase n) (p : Copies n N × Copies n N) : ℂ :=
  ∏ i, singleTerm (WithLp.ofLp (β i)) (x i) (p.1 i, p.2 i)

def jointVac {n N : ℕ} (β x : Fin N → Phase n) : ℝ := ∏ i, vacDensity (β i) (x i)

theorem tensor_term_factor {n N : ℕ} (β x : Fin N → Phase n) (p : Copies n N × Copies n N) :
    tensorTerm β x p = coherentTensor β p.1 p.2 * ∏ i, fockWigner (p.1 i) (p.2 i) (x i) := by
  simp only [tensorTerm, singleTerm, coherentTensor, Finset.prod_mul_distrib]

theorem tensor_pairing {n N : ℕ} (β x : Fin N → Phase n) :
    HasSum (tensorTerm β x) (jointVac β x : ℂ) ∧
      Summable (fun p => ‖tensorTerm β x p‖) ∧
      (∑' p, ‖tensorTerm β x p‖) ≤ ∏ i, envelope (β i) (x i) := by
  have h := product_pairing (fun i p => singleTerm (WithLp.ofLp (β i)) (x i) p)
    (fun i => (vacDensity (β i) (x i) : ℂ)) (fun i => envelope (β i) (x i))
    (fun i => single_pairing (β i) (x i))
  unfold tensorTerm jointVac
  rw [Complex.ofReal_prod]
  exact h

theorem measurable_tensorTerm {n N : ℕ} (β : Fin N → Phase n) (p : Copies n N × Copies n N) :
    Measurable (fun x => tensorTerm β x p) := by
  unfold tensorTerm singleTerm
  apply Finset.measurable_prod
  intro t _
  refine measurable_const.mul ?_
  unfold fockWigner
  apply measurable_const.mul
  apply Finset.measurable_prod
  intro j _
  unfold displacementMatrix
  fun_prop

theorem integrable_envelope {n : ℕ} (β : Phase n) : Integrable (envelope β) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (by norm_num : 0 < (1/2 : ℂ).re) 0 (0 : Phase n)
  have hh : Integrable (fun x : Phase n => Real.exp (-‖x‖^2/2)) := by
    convert h.norm using 1
    funext x
    rw [Complex.norm_exp]
    simp [pow_two, Complex.mul_re]
    ring
  exact hh.const_mul _

/-- Any bounded Wigner symbol tested in an arbitrary product of coherent inputs
acts by a classical Gaussian convolution. Both matrix indices are summed jointly. -/
theorem coherent_effect {n N : ℕ} (A : Matrix (Copies n N) (Copies n N) ℂ)
    (w : (Fin N → Phase n) → ℝ) (hw : HasWignerFunction A w) (β : Fin N → Phase n) :
    HasSum (fun p : Copies n N × Copies n N => A p.2 p.1 * coherentTensor β p.1 p.2)
      ((((2*Real.pi)^(n*N):ℝ):ℂ) * ∫ x, (w x:ℂ) * (jointVac β x:ℂ)) := by
  classical
  obtain ⟨hm, ⟨C, hC⟩, hea⟩ := hw
  let f (p : Copies n N × Copies n N) (x : Fin N → Phase n) := (w x:ℂ) * tensorTerm β x p
  have hf (p : Copies n N × Copies n N) : Measurable (f p) :=
    (Complex.measurable_ofReal.comp hm).mul (measurable_tensorTerm _ _)
  have hpt (x : Fin N → Phase n) : Summable (fun p => ‖f p x‖) := by
    simpa only [f, norm_mul] using (tensor_pairing β x).2.1.mul_left ‖(w x:ℂ)‖
  have henv : Integrable (fun x : Fin N → Phase n => C * ∏ i, envelope (β i) (x i)) :=
    (Integrable.fintype_prod (μ := fun _ => volume) (fun i => integrable_envelope (β i))).const_mul _
  have hint : Integrable (fun x : Fin N → Phase n => ∑' p, ‖f p x‖) := by
    refine henv.mono' ((Measurable.tsum fun p => (hf p).norm).aestronglyMeasurable) <| Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    simp only [f, norm_mul, tsum_mul_left, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hC x) (tensor_pairing β x).2.2 (tsum_nonneg fun _ => norm_nonneg _) ((abs_nonneg _).trans (hC x))
  have hs := hasSum_integral_of_dominated_convergence (μ := volume) (F := f)
    (f := fun x => (w x:ℂ)*(jointVac β x:ℂ)) (fun p x => ‖f p x‖)
    (fun p => (hf p).aestronglyMeasurable) (fun p => Filter.Eventually.of_forall fun x => le_rfl)
    (Filter.Eventually.of_forall hpt) hint (Filter.Eventually.of_forall fun x => (tensor_pairing β x).1.mul_left _)
  refine (hs.mul_left _).congr_fun fun p => ?_
  rw [hea p.2 p.1]
  simp only [f, tensor_term_factor]
  rw [mul_assoc, ← integral_mul_const]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

end
end WignerFinite
end

section
open WignerFinite MeasureTheory ProbabilityTheory
open scoped Matrix
namespace WignerFinite

def coord {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (x : EuclideanSpace ℝ J) :
    EuclideanSpace ℝ I := WithLp.toLp 2 (fun i => x (e i))

theorem coord_meas {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) :
    Measurable (coord e) := by
  unfold coord
  fun_prop

private lemma coord_inner {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (x : EuclideanSpace ℝ J) (u : EuclideanSpace ℝ I) :
    inner ℝ (coord e x) u = inner ℝ x (coord e.symm u) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← e.sum_comp (fun j => (coord e.symm u) j * x j)]
  simp [coord]

private lemma coord_quad {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (S : Matrix J J ℝ) (u : EuclideanSpace ℝ I) :
    u ⬝ᵥ (S.submatrix e e) *ᵥ u = (coord e.symm u) ⬝ᵥ S *ᵥ (coord e.symm u) := by
  unfold dotProduct Matrix.mulVec
  simp only [dotProduct]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← e.sum_comp]
  simp [coord]

theorem gaussian_coord {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (e : I ≃ J) (m : EuclideanSpace ℝ J) (S : Matrix J J ℝ) (hS : S.PosSemidef) :
    (multivariateGaussian m S).map (coord e) = multivariateGaussian (coord e m) (S.submatrix e e) := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply, integral_map (coord_meas _).aemeasurable (by fun_prop)]
  simp_rw [coord_inner]
  change charFun (multivariateGaussian m S) (coord e.symm u) = _
  rw [charFun_multivariateGaussian hS, charFun_multivariateGaussian (hS.submatrix e)]
  rw [coord_inner e.symm u m, coord_quad]; rfl

end WignerFinite
end

section
open WignerFinite BosonicLearn MeasureTheory ProbabilityTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity State)
open scoped ENNReal
namespace WignerFinite
noncomputable section
private lemma hasSum_pi_prod_of_nonneg {J : Type} (N : ℕ) : ∀ (f : Fin N → J → ℝ) (a : Fin N → ℝ),
    (∀ i k, 0 ≤ f i k) → (∀ i, HasSum (f i) (a i)) →
    HasSum (fun u : Fin N → J => ∏ i, f i (u i)) (∏ i, a i) := by
  induction N with
  | zero =>
    intro f a _ _
    simp
  | succ N ih =>
    intro f a hf0 hf
    have ih' := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i k => hf0 i.succ k) (fun i => hf i.succ)
    have hsum : Summable (fun p : J × (Fin N → J) => f 0 p.1 * ∏ i : Fin N, f i.succ (p.2 i)) :=
      Summable.mul_of_nonneg (f := f 0) (g := fun u : Fin N → J => ∏ i : Fin N, f i.succ (u i))
        (hf 0).summable ih'.summable (fun k => hf0 0 k)
        (fun u => Finset.prod_nonneg fun i _ => hf0 i.succ (u i))
    have hmul : HasSum (fun p : J × (Fin N → J) => f 0 p.1 * ∏ i : Fin N, f i.succ (p.2 i))
        (a 0 * ∏ i : Fin N, a i.succ) :=
      HasSum.mul (f := f 0) (g := fun u : Fin N → J => ∏ i : Fin N, f i.succ (u i)) (hf 0) ih' hsum
    rw [Fin.prod_univ_succ]
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => J).hasSum_iff]
    refine hmul.congr_fun fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

/-- `N` independent copies of a nonnegative convergent series. -/
lemma amplitude_sq_sum (a : ℂ) : HasSum (fun n => ‖amplitude a n‖^2) 1 := by
  have h : HasSum (fun k : ℕ => (Complex.normSq a)^k/(k.factorial:ℝ)) (Real.exp (Complex.normSq a)) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (Complex.normSq a)
  have e : Real.exp (-Complex.normSq a) * Real.exp (Complex.normSq a) = 1 := by
    rw [← Real.exp_add]; simp
  rw [← e]
  refine (h.mul_left _).congr_fun fun n => ?_
  have hfac : 0 < (n.factorial : ℝ) := by positivity
  have he : Real.exp (-Complex.normSq a / 2)^2 = Real.exp (-Complex.normSq a) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  simp only [amplitude, norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _), div_pow, mul_pow, he,
    Real.sq_sqrt hfac.le]
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Complex.sq_norm]; ring

lemma coherent_sq_sum {n : ℕ} (β : Phase n) :
    HasSum (fun u => ‖coherentVector (WithLp.ofLp β) u‖^2) 1 := by
  have h := hasSum_pi_prod_of_nonneg n (fun j k => ‖amplitude (ampVec (WithLp.ofLp β) j) k‖^2)
    (fun _ => 1) (fun _ _ => by positivity) (fun j => amplitude_sq_sum _)
  simpa only [coherent_prod, norm_prod, ← Finset.prod_pow, Finset.prod_const_one] using h

def tensorKet {n N : ℕ} (β : Fin N → Phase n) (u : Copies n N) :=
  ∏ i, coherentVector (WithLp.ofLp (β i)) (u i)

lemma coherent_tensor_dyad {n N : ℕ} (β : Fin N → Phase n) (u v : Copies n N) :
    coherentTensor β u v = tensorKet β u * star (tensorKet β v) := by
  simp [coherentTensor, tensorKet, Finset.prod_mul_distrib, star_prod]

lemma tensorKet_sq_sum {n N : ℕ} (β : Fin N → Phase n) :
    HasSum (fun u => ‖tensorKet β u‖ ^ 2) 1 := by
  have h := hasSum_pi_prod_of_nonneg N (fun i u => ‖coherentVector (WithLp.ofLp (β i)) u‖^2)
    (fun _ => 1) (fun _ _ => by positivity) (fun i => coherent_sq_sum _)
  simpa only [tensorKet, norm_prod, Finset.prod_pow, Finset.prod_const_one] using h

lemma coherentTensor_isDensity {n N : ℕ} (β : Fin N → Phase n) : IsDensity (coherentTensor β) := by
  let v := tensorKet β
  have hdiag (u : Copies n N) : (coherentTensor β u u).re = ‖v u‖^2 := by
    rw [coherent_tensor_dyad, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
  have hsum : HasSum (fun u => (coherentTensor β u u).re) 1 := by
    simp only [hdiag]; exact tensorKet_sq_sum _
  refine isDensity_of_posSemidef _ ?_ hsum.summable hsum.tsum_eq
  intro F z
  let x := ∑ i ∈ F, star (z i) * v i
  have eq : ∑ i ∈ F, ∑ j ∈ F, star (z i) * coherentTensor β i j * z j = x * star x := by
    simp only [x, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [coherent_tensor_dyad, star_mul', star_star, v]; ring
  rw [eq, Complex.star_def, Complex.mul_conj]; exact ⟨rfl, Complex.normSq_nonneg _⟩
end
end WignerFinite
end

section
open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
namespace WignerFinite
noncomputable section
abbrev vacuumCov (n : ℕ) := (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
lemma vacuum_pos (n : ℕ) : (vacuumCov n).PosDef := Matrix.PosDef.one.smul (by norm_num)
lemma vac_nonneg {n : ℕ} (m x : Phase n) : 0 ≤ vacDensity m x := by unfold vacDensity; positivity
lemma meas_vac {n : ℕ} (m : Phase n) : Measurable (vacDensity m) := by unfold vacDensity; fun_prop
lemma vacuum_pdf {n : ℕ} (m : Phase n) :
    multivariateGaussian m (vacuumCov n) = volume.withDensity (fun x => ENNReal.ofReal (vacDensity m x)) := by
  rw [BosonicResources.multivariateGaussian_density _ _ (vacuum_pos n)]
  congr 1; funext x; congr 1
  have hd : (vacuumCov n).det = (1/2:ℝ)^(n+n) := by simp [vacuumCov]
  have hi : (vacuumCov n)⁻¹ = (2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) := by
    apply Matrix.inv_eq_right_inv
    simp [vacuumCov, smul_smul]
  have hnorm : (WithLp.ofLp x-WithLp.ofLp m) ⬝ᵥ (WithLp.ofLp x-WithLp.ofLp m) = ‖x-m‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, pow_two]
  unfold vacDensity
  simp only [hd, hi, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm,
    Fintype.card_sum, Fintype.card_fin]
  rw [← mul_pow, show (2 * Real.pi) * (1/2:ℝ) = Real.pi by ring,
    pow_add, Real.sqrt_mul_self (by positivity : 0 ≤ Real.pi^n)]
  congr 2; ring

lemma vac_integrable {n : ℕ} (m : Phase n) : Integrable (vacDensity m) := by
  refine ⟨(meas_vac m).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (vac_nonneg m))]
  have h := congrArg (fun μ : Measure (Phase n) => μ Set.univ) (vacuum_pdf m)
  simp only [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
  change (∫⁻ x, ENNReal.ofReal (vacDensity m x)) < ⊤
  rw [← h]; norm_num

lemma pi_vacuum_pdf {n N : ℕ} (m : Fin N → Phase n) :
    Measure.pi (fun i => multivariateGaussian (m i) (vacuumCov n)) =
      volume.withDensity (fun x => ENNReal.ofReal (jointVac m x)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ x, ENNReal.ofReal (jointVac m x) ∂(Measure.pi fun _ => volume).restrict _) = _
  rw [Measure.restrict_pi_pi]
  have hI (i : Fin N) : Integrable (vacDensity (m i)) (volume.restrict (s i)) := (vac_integrable _).integrableOn
  have hpos (x : Fin N → Phase n) : 0 ≤ jointVac m x := Finset.prod_nonneg fun i _ => vac_nonneg _ _
  unfold jointVac
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hI) (Filter.Eventually.of_forall hpos)]
  rw [integral_fintype_prod_eq_prod, ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _
    rw [vacuum_pdf, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hI i)
      (Filter.Eventually.of_forall (vac_nonneg _))]
  · intro i _; exact integral_nonneg (vac_nonneg _)

lemma coherent_effect_expectation {n N : ℕ} (A : Matrix (Copies n N) (Copies n N) ℂ)
    (w : (Fin N → Phase n) → ℝ) (hw : BosonicResources.HasWignerFunction A w) (β : Fin N → Phase n) :
    HasSum (fun p : Copies n N × Copies n N => A p.2 p.1 * coherentTensor β p.1 p.2)
      ((((2*Real.pi)^(n*N):ℝ):ℂ) * (↑(∫ x, w x ∂Measure.pi (fun i => multivariateGaussian (β i) (vacuumCov n))):ℂ)) := by
  convert coherent_effect A w hw β using 2
  rw [pi_vacuum_pdf, integral_withDensity_eq_integral_toReal_smul]
  · rw [← integral_complex_ofReal]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    have hpos : 0 ≤ jointVac β x := Finset.prod_nonneg fun i _ => vac_nonneg _ _
    simp [ENNReal.toReal_ofReal hpos, mul_comm]
  · unfold jointVac vacDensity; fun_prop
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
end
end WignerFinite
end

section
open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal
namespace WignerFinite
noncomputable section
lemma gauss_add {I : Type} [Fintype I] [DecidableEq I]
    (m : EuclideanSpace ℝ I) (T C : Matrix I I ℝ) (hT : T.PosSemidef) (hC : C.PosSemidef) :
    ((multivariateGaussian m T).prod (multivariateGaussian 0 C)).map (fun p => p.1 + p.2) =
      multivariateGaussian m (T+C) := by
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_map_add_prod_eq_mul, Pi.mul_apply, charFun_multivariateGaussian hT,
    charFun_multivariateGaussian hC, charFun_multivariateGaussian (hT.add hC), ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Matrix.add_mulVec, dotProduct_add, Complex.ofReal_add]
  congr 1; ring

lemma gauss_translate {I : Type} [Fintype I] [DecidableEq I]
    (m : EuclideanSpace ℝ I) (C : Matrix I I ℝ) (hC : C.PosSemidef) :
    (multivariateGaussian 0 C).map (m + ·) = multivariateGaussian m C := by
  apply Measure.ext_of_charFun; funext u
  rw [charFun_map_const_add, charFun_multivariateGaussian hC, charFun_multivariateGaussian hC,
    ← Complex.exp_add, inner_zero_right, Complex.ofReal_zero, zero_mul, real_inner_comm u m]
  congr 1; ring

lemma pi_gauss_fubini {n N : ℕ} (m : Phase n)
    (T C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hT : T.PosSemidef) (hC : C.PosSemidef)
    (f : (Fin N → Phase n) → ℝ) (hf : Measurable f) (hbounded : ∃ C, ∀ x, |f x| ≤ C) :
    (∫ β, ∫ x, f x ∂Measure.pi (fun i : Fin N => multivariateGaussian (β i) C)
      ∂Measure.pi (fun _ : Fin N => multivariateGaussian m T)) =
        ∫ x, f x ∂Measure.pi (fun _ : Fin N => multivariateGaussian m (T+C)) := by
  let P := multivariateGaussian m T
  let Q := multivariateGaussian (0 : Phase n) C
  let d := Measure.pi (fun _ : Fin N => P)
  let v := Measure.pi (fun _ : Fin N => Q)
  have loc (β : Fin N → Phase n) : v.map (β + ·) = Measure.pi (fun i => multivariateGaussian (β i) C) := by
    change (Measure.pi (fun _ : Fin N => Q)).map (fun x i => β i + x i) = _
    rw [Measure.pi_map_pi (f := fun i => ((β i) + ·)) (by intros; fun_prop)]
    simp_rw [Q, gauss_translate _ C hC]
  have sumlaw : (d.prod v).map (fun p => p.1+p.2) = Measure.pi (fun _ : Fin N => multivariateGaussian m (T+C)) := by
    let e := MeasurableEquiv.arrowProdEquivProdArrow (Phase n) (Phase n) (Fin N)
    have hp : MeasurePreserving e (Measure.pi fun _ : Fin N => P.prod Q) (d.prod v) :=
      measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
    rw [← hp.map_eq, Measure.map_map (by fun_prop) hp.measurable]
    change (Measure.pi (fun _ : Fin N => P.prod Q)).map (fun x i => (x i).1 + (x i).2) = _
    rw [Measure.pi_map_pi (f := fun _ => (fun p : Phase n × Phase n => p.1+p.2)) (by intros; fun_prop)]
    simp_rw [P,Q,gauss_add m T C hT hC]
  rw [← sumlaw, integral_map (by fun_prop) hf.aestronglyMeasurable, integral_prod]
  · apply integral_congr_ae; refine Filter.Eventually.of_forall fun β => ?_
    dsimp only
    rw [← loc β, integral_map (by fun_prop) hf.aestronglyMeasurable]
  · obtain ⟨b,hb⟩ := hbounded
    apply Integrable.of_bound (hf.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable b
    exact Filter.Eventually.of_forall fun p => hb _
end
end WignerFinite
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity IsTraceClass
  NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open QAlgorithms.Papers.Independent.Support50.P14
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory
open scoped ENNReal Matrix

open BosonicLearn



namespace WignerFinite.MixtureBuild
noncomputable section

/-! ### `ℓ²` basics -/

open Classical in
/-- The basis vector `e_i` of `ℓ²(I)`. -/
def bv {I : Type} (i : I) : Hilbert I := lp.single 2 i (1 : ℂ)

private lemma bv_apply_self {I : Type} (i : I) : (bv i : Hilbert I) i = 1 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp

private lemma bv_apply_ne {I : Type} {i j : I} (h : j ≠ i) : (bv i : Hilbert I) j = 0 := by
  classical
  unfold bv
  rw [lp.single_apply]
  simp [h]

lemma inner_bv_left {I : Type} (i : I) (x : Hilbert I) : inner ℂ (bv i) x = x i := by
  classical
  unfold bv
  rw [lp.inner_single_left]
  simp

private lemma inner_bv_right {I : Type} (i : I) (x : Hilbert I) :
    inner ℂ x (bv i) = star (x i) := by
  classical
  unfold bv
  rw [lp.inner_single_right]
  simp

private lemma norm_bv {I : Type} (i : I) : ‖(bv i : Hilbert I)‖ = 1 := by
  classical
  unfold bv
  rw [lp.norm_single (by norm_num)]
  simp

private lemma hasSum_bv {I : Type} (x : Hilbert I) : HasSum (fun i => x i • (bv i : Hilbert I)) x := by
  classical
  have h := lp.hasSum_single (p := 2) (E := fun _ : I => ℂ) (by norm_num) x
  refine h.congr_fun fun i => ?_
  unfold bv
  rw [← lp.single_smul, smul_eq_mul, mul_one]

/-- Coordinates of the image of a vector under a bounded operator. -/
lemma clm_apply_hasSum {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I) :
    HasSum (fun w => y w * (A (bv w)) u) ((A y) u) := by
  have h := ((innerSL ℂ (bv u)).comp A).hasSum (hasSum_bv y)
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_bv_left, map_smul,
    smul_eq_mul] at h
  exact h

/-- A bounded operator on `ℓ²` is determined by its matrix. -/
private lemma clm_ext {I : Type} {A B : Hilbert I →L[ℂ] Hilbert I}
    (h : ∀ v u, (A (bv v)) u = (B (bv v)) u) : A = B := by
  ext y u
  refine (clm_apply_hasSum A y u).unique ?_
  refine (clm_apply_hasSum B y u).congr_fun fun w => ?_
  rw [h]

private lemma lp_sum_sq_le {I : Type} (l : Hilbert I) (G : Finset I) :
    ∑ u ∈ G, ‖l u‖ ^ 2 ≤ ‖l‖ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) l G
  simpa using h

/-- Cauchy–Schwarz in `ℓ²`, in absolute form. -/
lemma lp_cs {I : Type} (l r : Hilbert I) :
    Summable (fun u => ‖l u‖ * ‖r u‖) ∧ ∑' u, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
  have hb : ∀ s : Finset I, ∑ u ∈ s, ‖l u‖ * ‖r u‖ ≤ ‖l‖ * ‖r‖ := by
    intro s
    calc ∑ u ∈ s, ‖l u‖ * ‖r u‖
        ≤ √(∑ u ∈ s, ‖l u‖ ^ 2) * √(∑ u ∈ s, ‖r u‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt s _ _
      _ ≤ √(‖l‖ ^ 2) * √(‖r‖ ^ 2) :=
          mul_le_mul (Real.sqrt_le_sqrt (lp_sum_sq_le l s)) (Real.sqrt_le_sqrt (lp_sum_sq_le r s))
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = ‖l‖ * ‖r‖ := by rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hs := summable_of_sum_le (fun _ => by positivity) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

/-! ### Nuclear operators on `ℓ²` -/

/-- The matrix of a bounded operator. -/
def matOf {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Matrix I I ℂ :=
  fun u v => (A (bv v)) u

/-- `A = ∑ₖ |lₖ⟩⟨rₖ|` strongly, with `∑ₖ ‖lₖ‖‖rₖ‖ < ∞`. -/
private def IsNuc {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I) : Prop :=
  Summable (fun k => ‖l k‖ * ‖r k‖) ∧ ∀ x, HasSum (fun k => inner ℂ (r k) x • l k) (A x)

/-- The operator `∑ₖ |lₖ⟩⟨rₖ|`. -/
private def nucOp {I : Type} (l r : ℕ → Hilbert I) : Hilbert I →L[ℂ] Hilbert I :=
  ∑' k, (innerSL ℂ (r k)).smulRight (l k)

private lemma nucOp_isNuc {I : Type} (l r : ℕ → Hilbert I)
    (h : Summable (fun k => ‖l k‖ * ‖r k‖)) : IsNuc (nucOp l r) l r := by
  refine ⟨h, fun x => ?_⟩
  have hs : Summable (fun k => (innerSL ℂ (r k)).smulRight (l k)) := by
    refine Summable.of_norm ?_
    refine h.congr fun k => ?_
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm, mul_comm]
  have h2 := (ContinuousLinearMap.apply ℂ (Hilbert I) x).hasSum hs.hasSum
  simpa [nucOp] using h2

private lemma isNuc_entry {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) (u v : I) : HasSum (fun k => l k u * star (r k v)) (matOf A u v) := by
  have h2 := (innerSL ℂ (bv u)).hasSum (h.2 (bv v))
  simp only [innerSL_apply_apply, inner_bv_left, inner_bv_right, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h2
  refine h2.congr_fun fun k => ?_
  ring

/-- The nuclear expansion of the matrix of a nuclear operator. -/
private def expOf {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : NuclearExpansion (matOf A) :=
  ⟨l, r, h.1, fun i j => (isNuc_entry h i j).tsum_eq.symm⟩

/-- A nuclear expansion of the matrix of an operator is a nuclear decomposition of the operator. -/
private lemma isNuc_of_exp {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (e : NuclearExpansion (matOf A)) : IsNuc A e.left e.right := by
  have h := nucOp_isNuc e.left e.right e.summable
  have hA : nucOp e.left e.right = A := by
    refine clm_ext fun v u => ?_
    have h1 := (isNuc_entry h u v).tsum_eq
    rw [← e.coefficients u v] at h1
    exact h1.symm
  rwa [hA] at h

/-- Every trace-class array is the matrix of a nuclear operator. -/
private lemma exists_op {I : Type} (X : Matrix I I ℂ) (hX : IsTraceClass X) :
    ∃ (T : Hilbert I →L[ℂ] Hilbert I) (l r : ℕ → Hilbert I), IsNuc T l r ∧ matOf T = X := by
  obtain ⟨e⟩ := hX
  have h := nucOp_isNuc e.left e.right e.summable
  refine ⟨nucOp e.left e.right, e.left, e.right, h, ?_⟩
  funext u v
  rw [e.coefficients u v]
  exact (isNuc_entry h u v).tsum_eq.symm

private lemma isNuc_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I))
      (fun k => V (l k)) (fun k => V (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := (V : Hilbert I →L[ℂ] Hilbert I).hasSum (h.2 (V.symm x))
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

private lemma isNuc_comp {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (h : IsNuc A l r) :
    IsNuc (A ∘L (V : Hilbert I →L[ℂ] Hilbert I)) l (fun k => V.symm (r k)) := by
  refine ⟨by simpa using h.1, fun x => ?_⟩
  have h2 := h.2 (V x)
  refine h2.congr_fun fun k => ?_
  simp [LinearIsometryEquiv.inner_map_eq_flip]

/-- The trace of a nuclear operator. -/
private lemma isNuc_trace {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc A l r) : HasSum (fun u => matOf A u u) (∑' k, inner ℂ (r k) (l k)) := by
  set f : ℕ × I → ℂ := fun p => l p.1 p.2 * star (r p.1 p.2) with hf
  have hfs : Summable f := by
    refine Summable.of_norm ?_
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun k => ?_, ?_⟩
    · refine (lp_cs (l k) (r k)).1.congr fun u => ?_
      simp [hf]
    · refine Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => norm_nonneg _) (fun k => ?_) h.1
      refine le_trans (le_of_eq ?_) (lp_cs (l k) (r k)).2
      refine tsum_congr fun u => ?_
      simp [hf]
  have h1 : ∀ k, HasSum (fun u => f (k, u)) (inner ℂ (r k) (l k)) := by
    intro k
    have h3 := lp.hasSum_inner (𝕜 := ℂ) (r k) (l k)
    refine h3.congr_fun fun u => ?_
    simp [hf]
  have h2 : ∀ u, HasSum (fun k => f (k, u)) (matOf A u u) := fun u => isNuc_entry h u u
  have h4 : HasSum (fun k => inner ℂ (r k) (l k)) (∑' p, f p) := hfs.hasSum.prod_fiberwise h1
  rw [h4.tsum_eq]
  have h5 : HasSum (fun p : I × ℕ => f p.swap) (∑' p, f p) :=
    (Equiv.prodComm I ℕ).hasSum_iff.mpr hfs.hasSum
  exact h5.prod_fiberwise h2

/-! ### Positivity and densities -/

private lemma quad_form {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) (s : Finset I) (z : I → ℂ) :
    ∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j =
      inner ℂ (∑ i ∈ s, z i • (bv i : Hilbert I)) (A (∑ i ∈ s, z i • (bv i : Hilbert I))) := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left, inner_smul_right, inner_bv_left]
  unfold matOf
  rw [Complex.star_def]
  ring

/-- Positivity of the quadratic form of an operator. -/
private def IsPos {I : Type} (A : Hilbert I →L[ℂ] Hilbert I) : Prop :=
  ∀ y : Hilbert I, (inner ℂ y (A y)).im = 0 ∧ 0 ≤ (inner ℂ y (A y)).re

private lemma isPos_of_matrix {I : Type} (A : Hilbert I →L[ℂ] Hilbert I)
    (h : ∀ (s : Finset I) (z : I → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).re) : IsPos A := by
  intro y
  have hc : Continuous (fun x : Hilbert I => inner ℂ x (A x)) := by fun_prop
  have ht : Filter.Tendsto (fun s : Finset I => inner ℂ (∑ i ∈ s, y i • (bv i : Hilbert I))
      (A (∑ i ∈ s, y i • (bv i : Hilbert I)))) Filter.atTop (nhds (inner ℂ y (A y))) :=
    (hc.tendsto y).comp (hasSum_bv y)
  have hcl : IsClosed {c : ℂ | c.im = 0 ∧ 0 ≤ c.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_const Complex.continuous_re)
  refine hcl.mem_of_tendsto ht (Filter.Eventually.of_forall fun s => ?_)
  rw [← quad_form]
  exact h s (fun i => y i)

private lemma matOf_isPos {I : Type} {A : Hilbert I →L[ℂ] Hilbert I} (h : IsPos A)
    (s : Finset I) (z : I → ℂ) :
    (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf A i j * z j).re := by
  rw [quad_form]
  exact h _

private lemma isPos_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} (h : IsPos A) :
    IsPos ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L (V.symm : Hilbert I →L[ℂ] Hilbert I)) := by
  intro y
  have h1 : inner ℂ y (((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I)) y) = inner ℂ (V.symm y) (A (V.symm y)) := by
    rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm]
    rfl
  rw [h1]
  exact h _

/-- Unitary conjugation maps densities to densities. -/
private lemma density_conj {I : Type} (V : Hilbert I ≃ₗᵢ[ℂ] Hilbert I)
    {A : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I} (hA : IsNuc A l r)
    (hd : IsDensity (matOf A)) :
    IsDensity (matOf ((V : Hilbert I →L[ℂ] Hilbert I) ∘L A ∘L
      (V.symm : Hilbert I →L[ℂ] Hilbert I))) := by
  have hA' := isNuc_conj V hA
  refine ⟨⟨expOf hA'⟩, fun s z => matOf_isPos (isPos_conj V (isPos_of_matrix A hd.2.1)) s z, ?_⟩
  have h1 := Complex.hasSum_re (isNuc_trace hA)
  have h2 := Complex.hasSum_re (isNuc_trace hA')
  have h3 : (∑' k, inner ℂ (V (r k)) (V (l k))) = ∑' k, inner ℂ (r k) (l k) := by simp
  have h5 : (∑' k, inner ℂ (r k) (l k)).re = 1 := by
    rw [← hd.2.2.2]
    exact h1.tsum_eq.symm
  rw [h3, h5] at h2
  exact ⟨h2.summable, h2.tsum_eq⟩

/-! ### The multi-mode displacement operators -/

/-- The kernel of the multi-mode displacement `D(z)`. -/
private def Kd {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) : ℂ :=
  ∏ j, displacementMatrix (z j) (u j) (w j)

/-- The Weyl phase. -/
private def ph {n : ℕ} (a b : Fin n → ℂ) : ℂ :=
  ∏ j, Complex.exp ((a j * star (b j) - star (a j) * b j) / 2)

private lemma ph_neg_self {n : ℕ} (z : Fin n → ℂ) : ph (-z) z = 1 := by
  unfold ph
  refine Finset.prod_eq_one fun j _ => ?_
  have h : ((-z) j * star (z j) - star ((-z) j) * z j) / 2 = 0 := by
    simp only [Pi.neg_apply, star_neg]
    ring
  rw [h, Complex.exp_zero]

private lemma Kd_neg {n : ℕ} (z : Fin n → ℂ) (u w : Fin n → ℕ) :
    Kd (-z) w u = star (Kd z u w) := by
  unfold Kd
  rw [star_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact (displacementMatrix_unitary (z j) (w j) (u j)).1

private lemma Kd_zero {n : ℕ} (u w : Fin n → ℕ) :
    Kd (0 : Fin n → ℂ) u w = if u = w then 1 else 0 := by
  unfold Kd
  have h : ∀ j, displacementMatrix ((0 : Fin n → ℂ) j) (u j) (w j) =
      if u j = w j then 1 else 0 := fun j => (displacementMatrix_unitary 0 (u j) (w j)).2.1
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_ite_zero]
  simp [funext_iff]

private lemma Kd_mul {n : ℕ} (a b : Fin n → ℂ) (u v : Fin n → ℕ) :
    Summable (fun w : Fin n → ℕ => ‖Kd a u w‖ * ‖Kd b w v‖) ∧
    HasSum (fun w : Fin n → ℕ => Kd a u w * Kd b w v) (ph a b * Kd (a + b) u v) := by
  obtain ⟨h1, h2⟩ := displacementMatrix_prod_mul a b u v
  refine ⟨h1, ?_⟩
  unfold ph Kd
  rw [← Finset.prod_mul_distrib]
  exact h2

private lemma Kd_col_memℓp {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) :
    Memℓp (fun u : Fin n → ℕ => Kd z u w) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  refine (Kd_mul (-z) z w w).1.congr fun u => ?_
  rw [Kd_neg, norm_star]
  simp [sq]

/-- The `w`-th column of `D(z)`, as a vector of `ℓ²`. -/
private def colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Hilbert (Fin n → ℕ) :=
  ⟨fun u => Kd z u w, Kd_col_memℓp z w⟩

private lemma colV_apply {n : ℕ} (z : Fin n → ℂ) (w u : Fin n → ℕ) : colV z w u = Kd z u w := rfl

private lemma colV_inner {n : ℕ} (z : Fin n → ℂ) (w w' : Fin n → ℕ) :
    inner ℂ (colV z w) (colV z w') = if w = w' then 1 else 0 := by
  rw [lp.inner_eq_tsum]
  have h := (Kd_mul (-z) z w w').2
  rw [neg_add_cancel, Kd_zero, ph_neg_self, one_mul] at h
  rw [← h.tsum_eq]
  refine tsum_congr fun u => ?_
  rw [Kd_neg, colV_apply, colV_apply]
  simp [mul_comm]

private lemma colV_orthonormal {n : ℕ} (z : Fin n → ℂ) : Orthonormal ℂ (colV z) := by
  classical
  rw [orthonormal_iff_ite]
  intro w w'
  convert colV_inner z w w'

/-- The displacement `D(z)` as an isometry of `ℓ²`. -/
private def Dop {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) →ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  (colV_orthonormal z).orthogonalFamily.linearIsometry

private lemma Dop_bv {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : Dop z (bv w) = colV z w := by
  classical
  unfold Dop bv
  rw [OrthogonalFamily.linearIsometry_apply_single]
  simp

private lemma Dop_apply {n : ℕ} (z : Fin n → ℂ) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    HasSum (fun w => y w * Kd z u w) ((Dop z y) u) := by
  have h := clm_apply_hasSum (Dop z).toContinuousLinearMap y u
  simpa [Dop_bv, colV_apply] using h

/-- The Weyl relation for the displacement operators. -/
private lemma Dop_mul {n : ℕ} (a b : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop a (Dop b x) = ph a b • Dop (a + b) x := by
  have h : (Dop a).toContinuousLinearMap ∘L (Dop b).toContinuousLinearMap =
      ph a b • (Dop (a + b)).toContinuousLinearMap := by
    refine clm_ext fun v u => ?_
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, Dop_bv,
      smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    refine (Dop_apply a (colV b v) u).unique ?_
    refine (Kd_mul a b u v).2.congr_fun fun w => ?_
    exact mul_comm _ _
  exact DFunLike.congr_fun h x

private lemma colV_zero {n : ℕ} (w : Fin n → ℕ) : colV (0 : Fin n → ℂ) w = bv w := by
  ext u
  rw [colV_apply, Kd_zero]
  by_cases h : u = w
  · subst h
    simp [bv_apply_self]
  · simp [h, bv_apply_ne h]

private lemma Dop_zero {n : ℕ} (x : Hilbert (Fin n → ℕ)) : Dop (0 : Fin n → ℂ) x = x := by
  have h : (Dop (0 : Fin n → ℂ)).toContinuousLinearMap =
      ContinuousLinearMap.id ℂ (Hilbert (Fin n → ℕ)) :=
    clm_ext fun v u => by simp [Dop_bv, colV_zero]
  exact DFunLike.congr_fun h x

private lemma Dop_neg_cancel {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Dop (-z) (Dop z x) = x := by
  rw [Dop_mul, ph_neg_self, one_smul, neg_add_cancel, Dop_zero]

/-- The displacement `D(z)` as a unitary of `ℓ²`, with inverse `D(-z)`. -/
private def Deq {n : ℕ} (z : Fin n → ℂ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ) :=
  { toLinearEquiv :=
      { toFun := Dop z
        map_add' := (Dop z).map_add
        map_smul' := (Dop z).map_smul
        invFun := Dop (-z)
        left_inv := Dop_neg_cancel z
        right_inv := fun x => by
          have h := Dop_neg_cancel (-z) x
          rwa [neg_neg] at h }
    norm_map' := (Dop z).norm_map }

private lemma Deq_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    Deq z x = Dop z x := rfl

private lemma Deq_symm_apply {n : ℕ} (z : Fin n → ℂ) (x : Hilbert (Fin n → ℕ)) :
    (Deq z).symm x = Dop (-z) x := rfl

/-! ### The characteristic function -/

/-- The displacement amplitude of the Weyl operator `W(ξ)`. -/
private def zetaOf {n : ℕ} (ξ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => (-(ξ (j, 1) : ℂ) + Complex.I * (ξ (j, 0) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The displacement amplitude shifting the mean by `δ`. -/
private def zOf {n : ℕ} (δ : Fin n × Fin 2 → ℝ) : Fin n → ℂ :=
  fun j => ((δ (j, 0) : ℂ) + Complex.I * (δ (j, 1) : ℂ)) / (Real.sqrt 2 : ℂ)

/-- The characteristic function of a nuclear operator is `∑ₖ ⟨rₖ, W(ξ) lₖ⟩`. -/
private lemma char_eq {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf A) ξ = ∑' k, inner ℂ (r k) (Dop (zetaOf ξ) (l k)) := by
  have h1 : ∀ u : Fin n → ℕ, HasSum (fun v => matOf A u v * oscillatorWeylKernel ξ v u)
      (matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
    intro u
    have h := clm_apply_hasSum A (Dop (zetaOf ξ) (bv u)) u
    have h' : matOf (A ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (A (Dop (zetaOf ξ) (bv u))) u := rfl
    rw [h']
    refine h.congr_fun fun v => ?_
    rw [Dop_bv, colV_apply, mul_comm]
    rfl
  unfold oscillatorCharacteristic
  rw [tsum_congr fun u => (h1 u).tsum_eq, (isNuc_trace (isNuc_comp (Deq (zetaOf ξ)) hA)).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm, Deq_apply]

private lemma phase_alg (a a' c c' s : ℂ) (hs : s * s = 2) :
    (a / s * (c' / s) - a' / s * (c / s)) / 2 +
      (-(c / s) * (a' / s + c' / s) - -(c' / s) * (a / s + c / s)) / 2 = (a * c' - a' * c) / 2 := by
  have h : ∀ x y : ℂ, x / s * (y / s) = x * y / 2 := fun x y => by rw [div_mul_div_comm, hs]
  rw [show -(c / s) * (a' / s + c' / s) = -(c / s * (a' / s)) - c / s * (c' / s) by ring,
    show -(c' / s) * (a / s + c / s) = -(c' / s * (a / s)) - c' / s * (c / s) by ring,
    h, h, h, h, h, h]
  ring

private lemma phase_eq {n : ℕ} (δ ξ : Fin n × Fin 2 → ℝ) :
    ph (zetaOf ξ) (zOf δ) * ph (-zOf δ) (zetaOf ξ + zOf δ) =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  unfold ph meanForm
  rw [← Finset.prod_mul_distrib, Fintype.sum_prod_type]
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_add, Fin.sum_univ_two]
  congr 1
  simp only [zetaOf, zOf, Pi.neg_apply, Pi.add_apply, Complex.star_def, map_div₀, map_add, map_mul,
    map_neg, Complex.conj_ofReal, Complex.conj_I]
  rw [phase_alg _ _ _ _ _ hs]
  ring

/-- The characteristic function of the displaced operator. -/
private lemma char_conj {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic
        (matOf (((Deq (zOf δ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
          Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)) ∘L A ∘L
          (((Deq (zOf δ)).symm : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
          Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)))) ξ =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ := by
  rw [char_eq (isNuc_conj (Deq (zOf δ)) hA), char_eq hA, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h : (Deq (zOf δ)).symm (Dop (zetaOf ξ) (Deq (zOf δ) (l k))) =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) • Dop (zetaOf ξ) (l k) := by
    rw [Deq_symm_apply, Deq_apply, Dop_mul (zetaOf ξ), map_smul, Dop_mul, smul_smul, phase_eq,
      neg_add_cancel_comm_assoc]
  rw [LinearIsometryEquiv.inner_map_eq_flip, h, inner_smul_right]


/-! ### Uniform bounds -/

private lemma matOf_norm_le {I : Type} (B : Hilbert I →L[ℂ] Hilbert I) (u v : I) :
    ‖matOf B u v‖ ≤ ‖B‖ := by
  unfold matOf
  calc ‖(B (bv v)) u‖ ≤ ‖B (bv v)‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖B‖ * ‖(bv v : Hilbert I)‖ := B.le_opNorm _
    _ = ‖B‖ := by rw [norm_bv, mul_one]

private lemma matOf_eq_adjoint {I : Type} (B : Hilbert I →L[ℂ] Hilbert I) (u v : I) :
    matOf B u v = star ((ContinuousLinearMap.adjoint B (bv u)) v) := by
  rw [← inner_bv_right, ContinuousLinearMap.adjoint_inner_left, inner_bv_left]
  rfl

/-- Rows of the matrix of a bounded operator are square summable, uniformly. -/
lemma matOf_row_bound {I : Type} (B : Hilbert I →L[ℂ] Hilbert I) (y : Hilbert I) (u : I)
    (s : Finset I) : ∑ v ∈ s, ‖matOf B u v * y v‖ ≤ ‖B‖ * ‖y‖ := by
  have h := lp_cs (ContinuousLinearMap.adjoint B (bv u)) y
  calc ∑ v ∈ s, ‖matOf B u v * y v‖
      = ∑ v ∈ s, ‖(ContinuousLinearMap.adjoint B (bv u)) v‖ * ‖y v‖ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [norm_mul, matOf_eq_adjoint, norm_star]
    _ ≤ ∑' v, ‖(ContinuousLinearMap.adjoint B (bv u)) v‖ * ‖y v‖ :=
        h.1.sum_le_tsum s fun _ _ => by positivity
    _ ≤ ‖ContinuousLinearMap.adjoint B (bv u)‖ * ‖y‖ := h.2
    _ ≤ ‖B‖ * ‖y‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖ContinuousLinearMap.adjoint B (bv u)‖
            ≤ ‖ContinuousLinearMap.adjoint B‖ * ‖(bv u : Hilbert I)‖ :=
              (ContinuousLinearMap.adjoint B).le_opNorm _
          _ = ‖B‖ := by rw [norm_bv, mul_one, LinearIsometryEquiv.norm_map]

/-- The diagonal of the matrix of a nuclear operator is absolutely summable, with the nuclear
bound. -/
private lemma isNuc_diag_bound {I : Type} {N : Hilbert I →L[ℂ] Hilbert I} {l r : ℕ → Hilbert I}
    (h : IsNuc N l r) (s : Finset I) :
    ∑ u ∈ s, ‖matOf N u u‖ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
  have hk : ∀ u, Summable (fun k => ‖l k u‖ * ‖r k u‖) := fun u =>
    Summable.of_nonneg_of_le (fun k => by positivity)
      (fun k => mul_le_mul (lp.norm_apply_le_norm (by norm_num) _ _)
        (lp.norm_apply_le_norm (by norm_num) _ _) (norm_nonneg _) (norm_nonneg _)) h.1
  have h1 : ∀ u, ‖matOf N u u‖ ≤ ∑' k, ‖l k u‖ * ‖r k u‖ := by
    intro u
    rw [← (isNuc_entry h u u).tsum_eq]
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · simpa using hk u
    · refine tsum_congr fun k => ?_
      simp
  calc ∑ u ∈ s, ‖matOf N u u‖ ≤ ∑ u ∈ s, ∑' k, ‖l k u‖ * ‖r k u‖ :=
        Finset.sum_le_sum fun u _ => h1 u
    _ = ∑' k, ∑ u ∈ s, ‖l k u‖ * ‖r k u‖ := (Summable.tsum_finsetSum fun u _ => hk u).symm
    _ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
        refine Summable.tsum_le_tsum (fun k => ?_) (summable_sum fun u _ => hk u) h.1
        exact ((lp_cs (l k) (r k)).1.sum_le_tsum s (fun _ _ => by positivity)).trans
          (lp_cs (l k) (r k)).2

/-! ### Exchange of a bounded series with an integral -/

lemma fubini_bdd {Ω : Type} [MeasurableSpace Ω] (γ : Measure Ω) [IsFiniteMeasure γ]
    {ι : Type} [Countable ι] (F : ι → Ω → ℂ) (C : ℝ) (hm : ∀ i, Measurable (F i))
    (hb : ∀ x (s : Finset ι), ∑ i ∈ s, ‖F i x‖ ≤ C) :
    Measurable (fun x => ∑' i, F i x) ∧ (∀ x, Summable (fun i => F i x)) ∧
      Integrable (fun x => ∑' i, F i x) γ ∧
      HasSum (fun i => ∫ x, F i x ∂γ) (∫ x, ∑' i, F i x ∂γ) := by
  have hsum : ∀ x, Summable (fun i => ‖F i x‖) := fun x =>
    summable_of_sum_le (fun _ => norm_nonneg _) (hb x)
  have hsum' : ∀ x, Summable (fun i => F i x) := fun x => (hsum x).of_norm
  have hle : ∀ i x, ‖F i x‖ ≤ C := fun i x => by simpa using hb x {i}
  have hint : ∀ i, Integrable (F i) γ := fun i =>
    Integrable.of_bound (hm i).aestronglyMeasurable C (Filter.Eventually.of_forall (hle i))
  have hmeas : Measurable (fun x => ∑' i, F i x) := by
    refine measurable_of_tendsto_metrizable' Filter.atTop
      (f := fun (s : Finset ι) x => ∑ i ∈ s, F i x)
      (fun s => Finset.measurable_sum s fun i _ => hm i) ?_
    exact tendsto_pi_nhds.mpr fun x => (hsum' x).hasSum
  refine ⟨hmeas, hsum', ?_, ?_⟩
  · refine Integrable.of_bound hmeas.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
    exact (norm_tsum_le_tsum_norm (hsum x)).trans ((hsum x).tsum_le_of_sum_le (hb x))
  · refine hasSum_integral_of_summable_integral_norm hint ?_
    refine summable_of_sum_le (c := ∫ _, C ∂γ) (fun i => integral_nonneg fun _ => norm_nonneg _)
      fun s => ?_
    rw [← integral_finsetSum s fun i _ => (hint i).norm]
    exact integral_mono (integrable_finsetSum s fun i _ => (hint i).norm) (integrable_const C)
      fun x => hb x s

/-! ### Measurability of the displaced arrays -/

private lemma dm_continuous (m k : ℕ) : Continuous (fun z : ℂ => displacementMatrix z m k) := by
  unfold displacementMatrix
  fun_prop

private lemma Kd_measurable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (X : Ω → Fin n × Fin 2 → ℝ)
    (hX : ∀ a, Measurable (fun ω => X ω a)) (u w : Fin n → ℕ) :
    Measurable (fun ω => Kd (zOf (X ω)) u w) := by
  unfold Kd
  refine Finset.measurable_prod _ fun j _ => ?_
  refine (dm_continuous (u j) (w j)).measurable.comp ?_
  unfold zOf
  have h0 := hX (j, 0)
  have h1 := hX (j, 1)
  fun_prop

private lemma Dop_measurable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (X : Ω → Fin n × Fin 2 → ℝ)
    (hX : ∀ a, Measurable (fun ω => X ω a)) (y : Hilbert (Fin n → ℕ)) (u : Fin n → ℕ) :
    Measurable (fun ω => ((Dop (zOf (X ω)) y) u : ℂ)) := by
  refine measurable_of_tendsto_metrizable' Filter.atTop
    (f := fun (s : Finset (Fin n → ℕ)) ω => ∑ w ∈ s, y w * Kd (zOf (X ω)) u w)
    (fun s => Finset.measurable_sum s fun w _ => (Kd_measurable X hX u w).const_mul _) ?_
  exact tendsto_pi_nhds.mpr fun ω => Dop_apply (zOf (X ω)) y u

/-! ### The displaced operators -/

/-- The conjugate `D(z_δ) A D(z_δ)⁻¹` of an operator by the displacement shifting the mean by `δ`. -/
private def cj {n : ℕ} (A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (δ : Fin n × Fin 2 → ℝ) : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ) :=
  ((Deq (zOf δ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
    Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)) ∘L A ∘L
    (((Deq (zOf δ)).symm : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
      Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))

private lemma cj_isNuc {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ : Fin n × Fin 2 → ℝ) :
    IsNuc (cj A δ) (fun k => Deq (zOf δ) (l k)) (fun k => Deq (zOf δ) (r k)) :=
  isNuc_conj (Deq (zOf δ)) hA

private lemma cj_norm_le {n : ℕ} (A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (δ : Fin n × Fin 2 → ℝ) : ‖cj A δ‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x => ?_
  have h : ‖cj A δ x‖ = ‖A ((Deq (zOf δ)).symm x)‖ := by
    unfold cj
    simp
  rw [h]
  refine (A.le_opNorm _).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map]

private lemma cj_density {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (hd : IsDensity (matOf A))
    (δ : Fin n × Fin 2 → ℝ) : IsDensity (matOf (cj A δ)) :=
  density_conj (Deq (zOf δ)) hA hd

private lemma cj_char {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf (cj A δ)) ξ =
      Complex.exp (Complex.I * (meanForm δ ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ :=
  char_conj hA δ ξ

private lemma cj_measurable {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (X : Ω → Fin n × Fin 2 → ℝ)
    (hX : ∀ a, Measurable (fun ω => X ω a)) {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (u v : Fin n → ℕ) :
    Measurable (fun ω => matOf (cj A (X ω)) u v) := by
  refine measurable_of_tendsto_metrizable' Filter.atTop
    (f := fun (s : Finset ℕ) ω => ∑ k ∈ s,
      (Dop (zOf (X ω)) (l k)) u * star ((Dop (zOf (X ω)) (r k)) v))
    (fun s => Finset.measurable_sum s fun k _ =>
      (Dop_measurable X hX (l k) u).mul
        (continuous_star.measurable.comp (Dop_measurable X hX (r k) v))) ?_
  exact tendsto_pi_nhds.mpr fun ω => isNuc_entry (cj_isNuc hA (X ω)) u v

/-- The row sums of the Weyl pairing. -/
private lemma row_hasSum {n : ℕ} (B : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (ξ : Fin n × Fin 2 → ℝ) (u : Fin n → ℕ) :
    HasSum (fun v => matOf B u v * oscillatorWeylKernel ξ v u)
      (matOf (B ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
        Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u) := by
  have h := clm_apply_hasSum B (Dop (zetaOf ξ) (bv u)) u
  have h' : matOf (B ∘L ((Deq (zetaOf ξ) : Hilbert (Fin n → ℕ) ≃ₗᵢ[ℂ] Hilbert (Fin n → ℕ)) :
      Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))) u u = (B (Dop (zetaOf ξ) (bv u))) u := rfl
  rw [h']
  refine h.congr_fun fun v => ?_
  rw [Dop_bv, colV_apply, mul_comm]
  rfl

private lemma norm_colV {n : ℕ} (z : Fin n → ℂ) (w : Fin n → ℕ) : ‖colV z w‖ = 1 :=
  (colV_orthonormal z).1 w

/-- Uniform bound for the inner series of the Weyl pairing of the displaced arrays. -/
private lemma inner_bound {n : ℕ} (A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ))
    (δ ξ : Fin n × Fin 2 → ℝ) (u : Fin n → ℕ) (s : Finset (Fin n → ℕ)) :
    ∑ v ∈ s, ‖matOf (cj A δ) u v * oscillatorWeylKernel ξ v u‖ ≤ ‖A‖ := by
  have h := matOf_row_bound (cj A δ) (colV (zetaOf ξ) u) u s
  rw [norm_colV, mul_one] at h
  exact h.trans (cj_norm_le A δ)

/-- Uniform bound for the outer series of the Weyl pairing of the displaced arrays. -/
private lemma outer_bound {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ ξ : Fin n × Fin 2 → ℝ)
    (s : Finset (Fin n → ℕ)) :
    ∑ u ∈ s, ‖∑' v, matOf (cj A δ) u v * oscillatorWeylKernel ξ v u‖ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
  have h := isNuc_diag_bound (isNuc_comp (Deq (zetaOf ξ)) (cj_isNuc hA δ)) s
  simp only [LinearIsometryEquiv.norm_map] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [(row_hasSum (cj A δ) ξ u).tsum_eq]

/-- Uniform bound for the diagonal of the displaced arrays. -/
private lemma diag_bound {n : ℕ} {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)}
    {l r : ℕ → Hilbert (Fin n → ℕ)} (hA : IsNuc A l r) (δ : Fin n × Fin 2 → ℝ)
    (s : Finset (Fin n → ℕ)) :
    ∑ u ∈ s, ‖matOf (cj A δ) u u‖ ≤ ∑' k, ‖l k‖ * ‖r k‖ := by
  have h := isNuc_diag_bound (cj_isNuc hA δ) s
  simpa only [LinearIsometryEquiv.norm_map] using h


/-! ### Mixing displaced copies of a nuclear density -/

/-- The mixture of the displaced copies `D(X ω) A D(X ω)⁻¹` of a nuclear density over a probability
space is a density, with characteristic function `E[exp(i ξ·X)] χ_A(ξ)`. -/
private lemma mix_explicit {n : ℕ} {Ω : Type} [MeasurableSpace Ω] (γ : Measure Ω)
    [IsProbabilityMeasure γ] (X : Ω → Fin n × Fin 2 → ℝ) (hX : ∀ a, Measurable (fun ω => X ω a))
    {A : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ)} {l r : ℕ → Hilbert (Fin n → ℕ)}
    (hA : IsNuc A l r) (hAd : IsDensity (matOf A)) :
    IsDensity (fun u v => ∫ ω, matOf (cj A (X ω)) u v ∂γ) ∧
    ∀ ξ : Fin n × Fin 2 → ℝ,
      oscillatorCharacteristic (fun u v => ∫ ω, matOf (cj A (X ω)) u v ∂γ) ξ =
        (∫ ω, Complex.exp (Complex.I * (meanForm (X ω) ξ : ℂ)) ∂γ) *
          oscillatorCharacteristic (matOf A) ξ := by
  have hmeas : ∀ u v, Measurable (fun ω => matOf (cj A (X ω)) u v) := cj_measurable X hX hA
  have hint : ∀ u v, Integrable (fun ω => matOf (cj A (X ω)) u v) γ := fun u v =>
    Integrable.of_bound (hmeas u v).aestronglyMeasurable ‖A‖
      (Filter.Eventually.of_forall fun ω => (matOf_norm_le _ u v).trans (cj_norm_le A (X ω)))
  have hdens : ∀ ω, IsDensity (matOf (cj A (X ω))) := fun ω => cj_density hA hAd (X ω)
  set R : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ := fun u v => ∫ ω, matOf (cj A (X ω)) u v ∂γ with hR
  -- positivity
  have hpsd : ∀ (s : Finset (Fin n → ℕ)) (z : (Fin n → ℕ) → ℂ),
      (∑ i ∈ s, ∑ j ∈ s, star (z i) * R i j * z j).im = 0 ∧
      0 ≤ (∑ i ∈ s, ∑ j ∈ s, star (z i) * R i j * z j).re := by
    intro s z
    have hQint : Integrable (fun ω => ∑ i ∈ s, ∑ j ∈ s,
        star (z i) * matOf (cj A (X ω)) i j * z j) γ :=
      integrable_finsetSum s fun i _ => integrable_finsetSum s fun j _ =>
        ((hint i j).const_mul _).mul_const _
    have hQ : ∑ i ∈ s, ∑ j ∈ s, star (z i) * R i j * z j =
        ∫ ω, ∑ i ∈ s, ∑ j ∈ s, star (z i) * matOf (cj A (X ω)) i j * z j ∂γ := by
      rw [integral_finsetSum s fun i _ => integrable_finsetSum s fun j _ =>
        ((hint i j).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum s fun j _ => ((hint i j).const_mul _).mul_const _]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_mul_const, integral_const_mul]
    rw [hQ]
    have him := Complex.imCLM.integral_comp_comm hQint
    have hre := Complex.reCLM.integral_comp_comm hQint
    simp only [Complex.imCLM_apply, Complex.reCLM_apply] at him hre
    rw [← him, ← hre]
    refine ⟨?_, integral_nonneg fun ω => ((hdens ω).2.1 s z).2⟩
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ω => ((hdens ω).2.1 s z).1)]
    simp
  -- trace
  obtain ⟨-, hds, hdint, hdsum⟩ := fubini_bdd γ (fun u ω => matOf (cj A (X ω)) u u)
    (∑' k, ‖l k‖ * ‖r k‖) (fun u => hmeas u u) (fun ω s => diag_bound hA (X ω) s)
  have htr1 : ∀ ω, (∑' u, matOf (cj A (X ω)) u u).re = 1 := by
    intro ω
    rw [Complex.re_tsum (hds ω)]
    exact (hdens ω).2.2.2
  have htr : HasSum (fun u => (R u u).re) 1 := by
    have h := Complex.hasSum_re hdsum
    have hre := Complex.reCLM.integral_comp_comm hdint
    simp only [Complex.reCLM_apply] at hre
    rw [← hre, integral_congr_ae (Filter.Eventually.of_forall htr1)] at h
    simpa using h
  have hRd : IsDensity R := isDensity_of_posSemidef R hpsd htr.summable htr.tsum_eq
  refine ⟨hRd, fun ξ => ?_⟩
  -- the characteristic function
  have hin : ∀ u, Measurable (fun ω => ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u) ∧
      HasSum (fun v => R u v * oscillatorWeylKernel ξ v u)
        (∫ ω, ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u ∂γ) := by
    intro u
    obtain ⟨hm, -, -, hs⟩ := fubini_bdd γ
      (fun v ω => matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u) ‖A‖
      (fun v => (hmeas u v).mul_const _) (fun ω s => inner_bound A (X ω) ξ u s)
    refine ⟨hm, hs.congr_fun fun v => ?_⟩
    exact (integral_mul_const _ _).symm
  obtain ⟨-, -, -, hout⟩ := fubini_bdd γ
    (fun u ω => ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u)
    (∑' k, ‖l k‖ * ‖r k‖) (fun u => (hin u).1) (fun ω s => outer_bound hA (X ω) ξ s)
  have hchi : ∀ ω, ∑' u, ∑' v, matOf (cj A (X ω)) u v * oscillatorWeylKernel ξ v u =
      Complex.exp (Complex.I * (meanForm (X ω) ξ : ℂ)) * oscillatorCharacteristic (matOf A) ξ :=
    fun ω => cj_char hA (X ω) ξ
  rw [show oscillatorCharacteristic R ξ = ∑' u, ∑' v, R u v * oscillatorWeylKernel ξ v u from rfl,
    tsum_congr fun u => (hin u).2.tsum_eq, hout.tsum_eq,
    integral_congr_ae (Filter.Eventually.of_forall hchi), integral_mul_const]

/-! ### The vacuum -/

/-- The nuclear expansion of the vacuum projection: one term `|0⟩⟨0|`. -/
private def vl (n : ℕ) (k : ℕ) : Hilbert (Fin n → ℕ) := if k = 0 then bv 0 else 0

private lemma vl_summable (n : ℕ) : Summable (fun k => ‖vl n k‖ * ‖vl n k‖) := by
  refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
  have hk' : k ≠ 0 := by simpa using hk
  simp [vl, hk']

/-- The vacuum projection `|0⟩⟨0|`. -/
private def vacOp (n : ℕ) : Hilbert (Fin n → ℕ) →L[ℂ] Hilbert (Fin n → ℕ) := nucOp (vl n) (vl n)

private lemma vacOp_isNuc (n : ℕ) : IsNuc (vacOp n) (vl n) (vl n) :=
  nucOp_isNuc _ _ (vl_summable n)

/-- The entries of the coherent state `D(z_δ)|0⟩⟨0|D(z_δ)⁻¹`. -/
private lemma vac_entry {n : ℕ} (δ : Fin n × Fin 2 → ℝ) (u v : Fin n → ℕ) :
    matOf (cj (vacOp n) δ) u v = Kd (zOf δ) u 0 * star (Kd (zOf δ) v 0) := by
  have h := isNuc_entry (cj_isNuc (vacOp_isNuc n) δ) u v
  have h2 : HasSum (fun k => (Deq (zOf δ) (vl n k)) u * star ((Deq (zOf δ) (vl n k)) v))
      ((Deq (zOf δ) (vl n 0)) u * star ((Deq (zOf δ) (vl n 0)) v)) := by
    refine hasSum_single 0 fun k hk => ?_
    simp [vl, hk]
  rw [h.unique h2]
  simp only [vl, ↓reduceIte, Deq_apply, Dop_bv, colV_apply]

private lemma vac_mat {n : ℕ} (u v : Fin n → ℕ) :
    matOf (vacOp n) u v = if u = 0 ∧ v = 0 then 1 else 0 := by
  have h := isNuc_entry (vacOp_isNuc n) u v
  have h2 : HasSum (fun k => vl n k u * star (vl n k v)) (vl n 0 u * star (vl n 0 v)) := by
    refine hasSum_single 0 fun k hk => ?_
    simp [vl, hk]
  rw [h.unique h2]
  simp only [vl, ↓reduceIte]
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · subst hu hv
      simp [bv_apply_self]
    · subst hu
      simp [hv, bv_apply_ne hv]
  · simp [hu, bv_apply_ne hu]

/-- The interleaved-to-grouped reindexing of quadratures used by `IsGaussianState`. -/
private def qe {n : ℕ} (a : Fin n × Fin 2) : Fin n ⊕ Fin n :=
  if a.2 = 0 then Sum.inl a.1 else Sum.inr a.1

private lemma vac_exists (n : ℕ) : ∃ ρ : State (Occupation (Fin n)),
    ρ.coefficients = matOf (vacOp n) ∧
    IsGaussianState ρ 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  obtain ⟨ρ, hρ, hG⟩ := vacuum_isGaussianState n
  refine ⟨ρ, ?_, hG⟩
  funext u v
  rw [hρ, vac_mat]

/-- The vacuum state. -/
private def vacState (n : ℕ) : State (Occupation (Fin n)) := Classical.choose (vac_exists n)

private lemma vacState_coeff (n : ℕ) : (vacState n).coefficients = matOf (vacOp n) :=
  (Classical.choose_spec (vac_exists n)).1

private lemma vacState_gaussian (n : ℕ) :
    IsGaussianState (vacState n) 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) :=
  (Classical.choose_spec (vac_exists n)).2

private lemma vac_density (n : ℕ) : IsDensity (matOf (vacOp n)) :=
  vacState_coeff n ▸ (vacState n).density

private lemma vac_char (n : ℕ) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (matOf (vacOp n)) ξ =
      Complex.exp (((-varianceForm (fun a b => 2 * ((1 / 2 : ℝ) •
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) (qe a) (qe b)) ξ / 4 : ℝ) : ℂ) +
        Complex.I * (meanForm (fun a => (0 : Fin n ⊕ Fin n → ℝ) (qe a)) ξ : ℂ)) := by
  have h : GaussianAt (vacState n).coefficients (fun a => (0 : Fin n ⊕ Fin n → ℝ) (qe a))
      (fun a b => 2 * ((1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))
        (qe a) (qe b)) := vacState_gaussian n
  rw [← vacState_coeff]
  exact h.2 ξ

/-! ### The Gaussian mixture of coherent states -/

/-- The mixture `∫ D(x)|0⟩⟨0|D(x)⁻¹ dN(m, T)(x)` of coherent states. -/
private def mixArr {n : ℕ} (m : Fin n × Fin 2 → ℝ)
    (T : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ :=
  fun u v => ∫ ω : EuclideanSpace ℝ (Fin n × Fin 2), matOf (cj (vacOp n) (fun a => ω a)) u v
    ∂(ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) T)

private lemma mixArr_density {n : ℕ} (m : Fin n × Fin 2 → ℝ)
    (T : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) : IsDensity (mixArr m T) :=
  (mix_explicit (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) T)
    (fun ω a => ω a) (fun a => by fun_prop) (vacOp_isNuc n) (vac_density n)).1

private lemma mixArr_char {n : ℕ} (m : Fin n × Fin 2 → ℝ)
    (T : Matrix (Fin n × Fin 2) (Fin n × Fin 2) ℝ) (hT : T.PosSemidef) (ξ : Fin n × Fin 2 → ℝ) :
    oscillatorCharacteristic (mixArr m T) ξ =
      Complex.exp (Complex.I * (meanForm m ξ : ℂ) - ((varianceForm T ξ / 2 : ℝ) : ℂ)) *
        oscillatorCharacteristic (matOf (vacOp n)) ξ := by
  have h := (mix_explicit (ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) T)
    (fun ω a => ω a) (fun a => by fun_prop) (vacOp_isNuc n) (vac_density n)).2 ξ
  refine h.trans ?_
  congr 1
  have hc := ProbabilityTheory.charFun_multivariateGaussian (μ := WithLp.toLp 2 m) hT
    (WithLp.toLp 2 ξ)
  rw [charFun_apply] at hc
  have h1 : ∀ x : EuclideanSpace ℝ (Fin n × Fin 2),
      inner ℝ x (WithLp.toLp 2 ξ) = meanForm (fun a => x a) ξ := by
    intro x
    simp [meanForm, PiLp.inner_apply]
  have h2 : inner ℝ (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin n × Fin 2)) (WithLp.toLp 2 m) =
      meanForm m ξ := by
    simp [meanForm, PiLp.inner_apply, mul_comm]
  have h3 : ξ ⬝ᵥ T *ᵥ ξ = varianceForm T ξ := by
    simp only [varianceForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  calc ∫ ω : EuclideanSpace ℝ (Fin n × Fin 2),
        Complex.exp (Complex.I * (meanForm (fun a => ω a) ξ : ℂ))
          ∂ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) T
      = ∫ x : EuclideanSpace ℝ (Fin n × Fin 2),
          Complex.exp ((inner ℝ x (WithLp.toLp 2 ξ) : ℂ) * Complex.I)
            ∂ProbabilityTheory.multivariateGaussian (WithLp.toLp 2 m) T := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [h1]
        rw [mul_comm]
    _ = Complex.exp (Complex.I * (meanForm m ξ : ℂ) - ((varianceForm T ξ / 2 : ℝ) : ℂ)) := by
        rw [hc, h2]
        simp only [h3]
        congr 1
        push_cast
        ring

/-- For `S ⪰ ½·1` the mixture with `T = S - ½·1` is the Gaussian state `ρ(μ, S)`. -/
private lemma mix_gaussian {n : ℕ} (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hS : (S - (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosSemidef) :
    IsGaussianState ⟨mixArr (fun a => μ (qe a))
      ((S - (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix qe qe),
      mixArr_density _ _⟩ μ S := by
  have hsym : ∀ i j, S j i = S i j := by
    intro i j
    have h := hS.1.apply i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_trivial] at h
    have h1 : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) j i =
        (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) i j := by
      simp [Matrix.one_apply, eq_comm]
    rw [h1] at h
    linarith
  show GaussianAt _ (fun a => μ (qe a)) (fun a b => 2 * S (qe a) (qe b))
  refine gaussianAt_of_characteristic _ _ _ ?_ fun ξ => ?_
  · funext a b
    show 2 * S (qe b) (qe a) = 2 * S (qe a) (qe b)
    rw [hsym]
  · show oscillatorCharacteristic (mixArr _ _) ξ = _
    rw [mixArr_char _ _ (hS.submatrix qe) ξ, vac_char, ← Complex.exp_add]
    congr 1
    have hv : varianceForm (fun a b => 2 * S (qe a) (qe b)) ξ =
        2 * varianceForm ((S - (1 / 2 : ℝ) •
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).submatrix qe qe) ξ +
        varianceForm (fun a b => 2 * ((1 / 2 : ℝ) •
          (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) (qe a) (qe b)) ξ := by
      simp only [varianceForm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hm0 : meanForm (fun a => (0 : Fin n ⊕ Fin n → ℝ) (qe a)) ξ = 0 := by
      simp [meanForm]
    rw [hv, hm0]
    push_cast
    ring


private def ungroup {n : ℕ} (a : Fin n ⊕ Fin n) : Fin n × Fin 2 :=
  a.elim (fun i => (i,0)) (fun i => (i,1))

private def assocIdx (n : ℕ) : (Fin n × Fin 2) ≃ (Fin n ⊕ Fin n) where
  toFun := qe
  invFun := ungroup
  left_inv a := by rcases a with ⟨i,j⟩; fin_cases j <;> simp [qe,ungroup]
  right_inv a := by cases a <;> simp [qe,ungroup]

private lemma disp_amp (z : ℂ) (m : ℕ) : displacementMatrix z m 0 = amplitude z m := by
  simp [displacementMatrix, amplitude]
  have h : (Real.sqrt (m.factorial : ℝ):ℂ)^2 = (m.factorial:ℂ) := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (m.factorial:ℝ) by positivity)
  have hn : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have hr : (Real.sqrt (m.factorial:ℝ):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (show 0 < (m.factorial:ℝ) by positivity)).ne'
  field_simp [hr]
  linear_combination z^m * h


private lemma coherent_entry {n : ℕ} (x : Phase n) (u v : Fin n → ℕ) :
    matOf (cj (vacOp n) (fun a => x (qe a))) u v =
      coherentVector (WithLp.ofLp x) u * star (coherentVector (WithLp.ofLp x) v) := by
  rw [vac_entry]
  have hx (k : Fin n → ℕ) : Kd (zOf (fun a => x (qe a))) k 0 = coherentVector (WithLp.ofLp x) k := by
    simp only [Kd, Pi.zero_apply, disp_amp, coherent_prod]
    apply Finset.prod_congr rfl
    intro j _
    simp [zOf, ampVec, modeAlpha, qe]
  rw [hx,hx]

/-- A Gaussian state above vacuum noise is the classical mixture of coherent dyads. -/
theorem coherent_mixture {n : ℕ} (ρ : State (Occupation (Fin n)))
    (m : Phase n) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hG : IsGaussianState ρ (WithLp.ofLp m) S)
    (hS : (S - (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosSemidef)
    (u v : Occupation (Fin n)) :
    ρ.coefficients u v = ∫ x : Phase n, coherentVector (WithLp.ofLp x) u * star (coherentVector (WithLp.ofLp x) v)
      ∂(ProbabilityTheory.multivariateGaussian m (S-(1/2:ℝ) • 1)) := by
  let T := S - (1/2:ℝ) • 1
  let R : State (Occupation (Fin n)) := ⟨mixArr (fun a => m (qe a)) (T.submatrix qe qe), mixArr_density _ _⟩
  have hR : IsGaussianState R (WithLp.ofLp m) S := mix_gaussian (WithLp.ofLp m) S hS
  have eq := state_ext_characteristic ρ R (fun ξ => (hG.2 ξ).trans (hR.2 ξ).symm)
  rw [eq]
  change (∫ x, matOf (cj (vacOp n) (fun a => x a)) u v
    ∂ProbabilityTheory.multivariateGaussian (coord (assocIdx n) m) (T.submatrix (assocIdx n) (assocIdx n))) = _
  rw [← gaussian_coord _ m T hS, integral_map (coord_meas _).aemeasurable]
  · exact integral_congr_ae (Filter.Eventually.of_forall fun x => coherent_entry x u v)
  · exact (cj_measurable (fun (x : EuclideanSpace ℝ (Fin n × Fin 2)) a => x a)
      (fun _ => by fun_prop) (vacOp_isNuc n) u v).aestronglyMeasurable

end
end WignerFinite.MixtureBuild
end

section
open WignerFinite WignerFinite.MixtureBuild BosonicLearn MeasureTheory ProbabilityTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity State)
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal Matrix
namespace WignerFinite
noncomputable section
private def ket {n N : ℕ} (β : Fin N → Phase n) : Hilbert (Copies n N) :=
  ⟨tensorKet β, (memℓp_gen_iff (p := 2) (by norm_num)).mpr (by simpa using (tensorKet_sq_sum β).summable)⟩
private lemma ket_apply {n N : ℕ} (β : Fin N → Phase n) (i : Copies n N) : (ket β) i = tensorKet β i := rfl
private lemma ket_norm {n N : ℕ} (β : Fin N → Phase n) : ‖ket β‖ = 1 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (ket β)
  have h' : ‖ket β‖^2 = ∑' u, ‖tensorKet β u‖^2 := by simpa [ket] using h
  rw [(tensorKet_sq_sum β).tsum_eq] at h'
  nlinarith [norm_nonneg (ket β)]
private lemma ket_meas {n N : ℕ} (u : Copies n N) : Measurable (fun β : Fin N → Phase n => tensorKet β u) := by
  unfold tensorKet coherentVector
  fun_prop

private lemma cq_row {n N : ℕ} (F : Hilbert (Copies n N) →L[ℂ] Hilbert (Copies n N))
    (β : Fin N → Phase n) (i : Copies n N) :
    HasSum (fun j => matOf F i j * coherentTensor β j i) ((F (ket β)) i * star (tensorKet β i)) := by
  have hj := clm_apply_hasSum F (ket β) i
  have h' : HasSum (fun j => matOf F i j * tensorKet β j) ((F (ket β)) i) := by
    refine hj.congr_fun fun j => ?_
    rw [ket_apply, mul_comm]; rfl
  refine (h'.mul_right _).congr_fun fun j => ?_
  rw [coherent_tensor_dyad, mul_assoc]

/-- A bounded effect commutes with a classical mixture of arbitrary coherent product states. -/
theorem coherent_mix_born {n N : ℕ} {O : Type} [MeasurableSpace O] (P : FockPOVM (Copies n N) O)
    (s : Set O) (hs : MeasurableSet s) (γ : Measure (Fin N → Phase n)) [IsProbabilityMeasure γ] :
    (∑' i, ∑' j, P.effect s i j * ∫ β, coherentTensor β j i ∂γ) =
      ∫ β, (∑' i, ∑' j, P.effect s i j * coherentTensor β j i) ∂γ := by
  classical
  obtain ⟨F,hF,-,-,hmat⟩ := effect_matrix_operator (P.effect s) (P.effect_form s hs)
  have hE (i j) : P.effect s i j = matOf F i j := by
    have he (i : Copies n N) : lp.single 2 i (1:ℂ) = (bv i : Hilbert (Copies n N)) := by
      ext j
      simp only [bv, lp.single_apply]
      by_cases hj : j = i
      · subst j; simp
      · simp [Pi.single, Function.update, hj]
    rw [← hmat, he, he, inner_bv_left]; rfl
  have hmeas (i j : Copies n N) : Measurable (fun β : Fin N → Phase n => matOf F i j * coherentTensor β j i) := by
    simp_rw [coherent_tensor_dyad]
    exact measurable_const.mul ((ket_meas _).mul (continuous_star.measurable.comp (ket_meas _)))
  have hinner (i : Copies n N) := fubini_bdd γ (fun j β => matOf F i j * coherentTensor β j i) 1 (hmeas i) (by
    intro β s
    simp only [coherent_tensor_dyad, ← mul_assoc, norm_mul, norm_star, ← Finset.sum_mul]
    have hb := matOf_row_bound F (ket β) i s
    have h1 : (∑ j ∈ s, ‖matOf F i j‖ * ‖tensorKet β j‖) ≤ 1 := by
      simpa only [norm_mul, ket_apply, ket_norm, mul_one] using hb.trans (by simpa only [ket_norm, mul_one] using hF)
    have hi : ‖tensorKet β i‖ ≤ 1 := (lp.norm_apply_le_norm (by norm_num) (ket β) i).trans (ket_norm β).le
    exact mul_le_one₀ h1 (norm_nonneg _) hi)
  have hout := fubini_bdd γ (fun i β => ∑' j, matOf F i j * coherentTensor β j i) 1 (fun i => (hinner i).1) (by
    intro β s
    simp_rw [(cq_row F β _).tsum_eq, norm_mul, norm_star]
    have hc := lp_cs (F (ket β)) (ket β)
    have hb := (hc.1.sum_le_tsum s (fun _ _ => by positivity)).trans hc.2
    have hop := F.le_opNorm (ket β)
    simpa only [ket_apply, ket_norm, mul_one] using hb.trans (by simpa only [ket_norm, mul_one] using hop.trans (by simpa only [ket_norm, mul_one] using hF)))
  simp only [hE]
  calc
    _ = ∑' i, ∑' j, ∫ β, matOf F i j * coherentTensor β j i ∂γ := by simp_rw [integral_const_mul]
    _ = _ := by simp_rw [fun i => (hinner i).2.2.2.tsum_eq]; exact hout.2.2.2.tsum_eq

theorem tensor_coherent_mixture {n : ℕ} (N : ℕ) (ρ : State (Occupation (Fin n))) (m : Phase n)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hG : IsGaussianState ρ (WithLp.ofLp m) S)
    (hS : (S-vacuumCov n).PosSemidef) (u v : Copies n N) :
    WildeQIT.Schumacher.tensorPow N ρ.coefficients u v = ∫ β, coherentTensor β u v
      ∂Measure.pi (fun _ : Fin N => multivariateGaussian m (S-vacuumCov n)) := by
  unfold coherentTensor WildeQIT.Schumacher.tensorPow
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin N => multivariateGaussian m (S-vacuumCov n))
    (fun i (x : Phase n) => coherentVector (WithLp.ofLp x) (u i) * star (coherentVector (WithLp.ofLp x) (v i)))]
  simp only [Matrix.of_apply]
  exact Finset.prod_congr rfl fun k _ => coherent_mixture ρ m S hG hS (u k) (v k)

set_option maxHeartbeats 1500000 in
theorem coherent_iterated {n N : ℕ} (A : Matrix (Copies n N) (Copies n N) ℂ)
    (w : (Fin N → Phase n) → ℝ) (hw : BosonicResources.HasWignerFunction A w) (β : Fin N → Phase n) :
    (∑' i, ∑' j, A i j * coherentTensor β j i) =
      ((((2*Real.pi)^(n*N):ℝ):ℂ) * (↑(∫ x, w x ∂Measure.pi (fun i => multivariateGaussian (β i) (vacuumCov n))):ℂ)) := by
  have hh := coherent_effect_expectation A w hw β
  have hh' : HasSum (fun p : Copies n N × Copies n N => A p.1 p.2 * coherentTensor β p.2 p.1) _ :=
    (Equiv.prodComm _ _).hasSum_iff.mpr hh
  exact hh'.summable.tsum_prod.symm.trans hh'.tsum_eq

private lemma tensorPow_apply {a : Type} (N : ℕ) (M : Matrix a a ℂ) (x y : Fin N → a) :
    WildeQIT.Schumacher.tensorPow N M x y = ∏ i, M (x i) (y i) := rfl

private lemma isDensity_tensorPow_zero {a : Type} (M : Matrix a a ℂ) :
    IsDensity (WildeQIT.Schumacher.tensorPow 0 M) := by
  have hX : ∀ x y : Fin 0 → a, WildeQIT.Schumacher.tensorPow 0 M x y = 1 := by
    intro x y
    rw [tensorPow_apply]
    simp
  refine isDensity_of_posSemidef _ ?_ ?_ ?_
  · intro s z
    have h : ∑ i ∈ s, ∑ j ∈ s, star (z i) * WildeQIT.Schumacher.tensorPow 0 M i j * z j =
        star (∑ i ∈ s, z i) * ∑ i ∈ s, z i := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hX, mul_one]
    rw [h]
    have h2 : star (∑ i ∈ s, z i) * ∑ i ∈ s, z i = ((Complex.normSq (∑ i ∈ s, z i) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    rw [h2]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; exact Complex.normSq_nonneg _⟩
  · exact (hasSum_fintype _).summable
  · rw [tsum_fintype]
    simp [hX]

lemma isDensity_tensorPow {a : Type} (M : Matrix a a ℂ) (hM : IsDensity M) (N : ℕ) :
    IsDensity (WildeQIT.Schumacher.tensorPow N M) := by
  induction N with
  | zero => exact isDensity_tensorPow_zero M
  | succ N ih =>
    have h := isDensity_reindex (Fin.consEquiv fun _ : Fin (N + 1) => a) (isDensity_prod hM ih)
    have heq : (fun i j : Fin (N + 1) → a =>
        (fun p q : a × (Fin N → a) => M p.1 q.1 * WildeQIT.Schumacher.tensorPow N M p.2 q.2)
          ((Fin.consEquiv fun _ : Fin (N + 1) => a).symm i)
          ((Fin.consEquiv fun _ : Fin (N + 1) => a).symm j)) =
        WildeQIT.Schumacher.tensorPow (N + 1) M := by
      funext x y
      simp [tensorPow_apply, Fin.prod_univ_succ, Fin.consEquiv, Fin.tail]
    rw [heq] at h
    exact h


end
end WignerFinite
end

section
open WignerFinite BosonicLearn BosonicResources MeasureTheory ProbabilityTheory
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity State)
open scoped ENNReal Matrix
namespace WignerFinite
noncomputable section
private abbrev scale (n N : ℕ) : ℝ := (2*Real.pi)^(n*N)
private lemma symbol_prob {X : Type} [MeasurableSpace X] (γ : Measure X) [IsProbabilityMeasure γ]
    (w : X → ℝ) (hm : Measurable w) (hb : ∃ C, ∀ x, |w x| ≤ C) (hw : ∀ x, 0 ≤ w x)
    (c : ℝ) (hc : 0 ≤ c) :
    ENNReal.ofReal (c * ∫ x, w x ∂γ) = ∫⁻ x, ENNReal.ofReal (c*w x) ∂γ := by
  obtain ⟨C,hC⟩ := hb
  have hi : Integrable w γ := Integrable.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul c)
    (Filter.Eventually.of_forall fun x => mul_nonneg hc (hw x))]

private lemma coherent_law_symbol {n N : ℕ} {O : Type} [MeasurableSpace O] (P : FockPOVM (Copies n N) O)
    (s : Set O) (hs : MeasurableSet s) (w) (hw : HasWignerFunction (P.effect s) w)
    (hpos : ∀ x, 0 ≤ w x) (β : Fin N → Phase n) :
    P.law (coherentTensor β) s =
      ∫⁻ x, ENNReal.ofReal (scale n N*w x) ∂Measure.pi (fun i => multivariateGaussian (β i) (vacuumCov n)) := by
  rw [P.law_born _ (coherentTensor_isDensity _) _ hs, coherent_iterated _ _ hw]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  exact symbol_prob _ _ hw.1 hw.2.1 hpos _ (by positivity)

private lemma gaussian_law_symbol {n N : ℕ} {O : Type} [MeasurableSpace O] (P : FockPOVM (Copies n N) O)
    (s : Set O) (hs : MeasurableSet s) (w) (hw : HasWignerFunction (P.effect s) w)
    (hpos : ∀ x, 0 ≤ w x) (ρ : State (Occupation (Fin n))) (m : Phase n)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hG : IsGaussianState ρ (WithLp.ofLp m) S)
    (hS : (S-vacuumCov n).PosSemidef) :
    P.law (WildeQIT.Schumacher.tensorPow N ρ.coefficients) s =
      ∫⁻ x, ENNReal.ofReal (scale n N*w x) ∂Measure.pi (fun _ : Fin N => multivariateGaussian m S) := by
  rw [P.law_born _ (isDensity_tensorPow _ ρ.density _) _ hs]
  simp_rw [tensor_coherent_mixture N ρ m S hG hS]
  rw [coherent_mix_born _ _ hs]
  simp_rw [coherent_iterated _ _ hw]
  rw [integral_const_mul, integral_complex_ofReal,
    pi_gauss_fubini m (S-vacuumCov n) (vacuumCov n) hS (vacuum_pos _).posSemidef w hw.1 hw.2.1,
    sub_add_cancel]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  exact symbol_prob _ _ hw.1 hw.2.1 hpos _ (by positivity)

open scoped MatrixOrder
private theorem br_pi_gaussian_ac_fin (n : ℕ) :
    (Measure.pi fun _ : Fin n => gaussianReal 0 1) ≪
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty _ Fin.elim0, Measure.pi_of_empty _ Fin.elim0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).map_eq
    have hq := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0).map_eq
    have h : (Measure.pi fun _ : Fin (n+1) => gaussianReal 0 1).map e ≪
        (Measure.pi fun _ : Fin (n+1) => (volume : Measure ℝ)).map e := by
      rw [hp, hq]
      exact (gaussianReal_absolutelyContinuous 0 one_ne_zero).prod ih
    simpa only [MeasurableEquiv.map_symm_map] using h.map e.symm.measurable

private theorem br_stdGaussian_ac (d : Type) [Fintype d] :
    stdGaussian (EuclideanSpace ℝ d) ≪ volume := by
  let e : Fin (Fintype.card d) ≃ d := (Fintype.equivFin d).symm
  have hp := (measurePreserving_piCongrLeft (fun _ : d => gaussianReal 0 1) e).map_eq
  have hq := (measurePreserving_piCongrLeft (fun _ : d => (volume : Measure ℝ)) e).map_eq
  have hac := (br_pi_gaussian_ac_fin (Fintype.card d)).map (MeasurableEquiv.piCongrLeft (fun _ : d => ℝ) e).measurable
  rw [hp, hq] at hac
  rw [← map_pi_eq_stdGaussian, ← (PiLp.volume_preserving_toLp d).map_eq]
  exact hac.map (WithLp.measurable_toLp 2 _)

private theorem br_gaussian_ac {d : Type} [Fintype d] [DecidableEq d]
    (μ : EuclideanSpace ℝ d) (S : Matrix d d ℝ) (hS : S.PosDef) :
    multivariateGaussian μ S ≪ volume := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  have hdet : (CFC.sqrt S).det ≠ 0 := by
    have h := congrArg Matrix.det (CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg)
    rw [Matrix.det_mul] at h
    intro hzero
    rw [hzero, zero_mul] at h
    exact hS.det_pos.ne' h.symm
  have hd : T.det ≠ 0 := by
    change LinearMap.det (Matrix.toLin (PiLp.basisFun 2 ℝ d) (PiLp.basisFun 2 ℝ d) (CFC.sqrt S)) ≠ 0
    rwa [LinearMap.det_toLin]
  have hlin := Measure.ContinuousLinearMap.quasiMeasurePreserving volume T hd
  have hshift := quasiMeasurePreserving_add_left (G := EuclideanSpace ℝ d) volume μ
  have hmap := hshift.comp hlin
  exact ((br_stdGaussian_ac d).map hmap.measurable).trans hmap.absolutelyContinuous


set_option maxHeartbeats 1500000 in
private lemma gauss_dominated {n : ℕ} (m : Phase n) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hS : (S-vacuumCov n).PosSemidef) : multivariateGaussian m S ≪ multivariateGaussian 0 (vacuumCov n) := by
  have hpd : S.PosDef := by simpa only [sub_add_cancel] using Matrix.PosDef.posSemidef_add hS (vacuum_pos n)
  refine (br_gaussian_ac m S hpd).trans ?_
  rw [vacuum_pdf]
  apply withDensity_absolutelyContinuous' ((meas_vac _).ennreal_ofReal.aemeasurable)
  exact Filter.Eventually.of_forall fun x => ENNReal.ofReal_ne_zero_iff.mpr (by unfold vacDensity; positivity)

/-- Finite-outcome classical POVMs on products of Gaussian states above vacuum
noise are simulations from independent Wigner Gaussian samples. -/
theorem classical_gaussian_finite {n N : ℕ} {O : Type} [Fintype O] [Nonempty O] [MeasurableSpace O]
    [MeasurableSingletonClass O] (P : FockPOVM (Copies n N) O) (hP : IsClassical P) :
    ∃ K : Kernel (Fin N → Phase n) O, IsMarkovKernel K ∧ ∀ (ρ : State (Occupation (Fin n)))
      (m : Phase n) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ), IsGaussianState ρ (WithLp.ofLp m) S →
        (S-vacuumCov n).PosSemidef → ∀ i, P.law (WildeQIT.Schumacher.tensorPow N ρ.coefficients) {i} =
          ((Measure.pi fun _ : Fin N => multivariateGaussian m S).bind K) {i} := by
  classical
  choose w hw hp using fun i : O => hP {i} (measurableSet_singleton i)
  let weight i (x : Fin N → Phase n) := ENNReal.ofReal (scale n N*w i x)
  have hm (i : O) : Measurable (weight i) := (measurable_const.mul (hw i).1).ennreal_ofReal
  let base := Measure.pi (fun _ : Fin N => multivariateGaussian (0 : Phase n) (vacuumCov n))
  have hsum : ∀ᵐ x ∂base, ∑ i, weight i x = 1 := by
    refine GaussianTranslate.product_gaussian_normalization (1/2:ℝ) (by norm_num) _ (Finset.measurable_fun_sum _ fun i _ => hm i) ?_
    intro β
    rw [lintegral_finsetSum _ (fun i _ => hm i)]
    have := P.law_prob _ (coherentTensor_isDensity β)
    have hi (i : O) := coherent_law_symbol P {i} (measurableSet_singleton i) _ (hw i) (hp i) β
    dsimp only [weight]
    simp_rw [← hi]
    simp
  obtain ⟨K,hK,hweight⟩ := GaussianTranslate.correct_finite_weights base weight hm hsum
  refine ⟨K,hK,fun ρ m S hG hS i => ?_⟩
  rw [hweight _ (GaussianTranslate.pi_gaussian_domination _ _ (fun _ => gauss_dominated m S hS))]
  exact gaussian_law_symbol P {i} (measurableSet_singleton i) _ (hw i) (hp i) ρ m S hG hS
end
end WignerFinite
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize IsDensity NuclearExpansion)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix ComplexOrder

open BosonicLearn

noncomputable section

/-! ### Numerical part of the proof -/

private lemma inv_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosDef) (c : ℝ) (hc : 0 < c)
    (hAc : (((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A).PosSemidef) :
    (A⁻¹ - ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAh : Aᴴ = A := hA.isHermitian.eq
  have hAih : (A⁻¹)ᴴ = A⁻¹ := hA.isHermitian.inv.eq
  have hc1 : (((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.isHermitian.inv.sub hc1) fun v => ?_
  set x : Fin n → ℂ := A⁻¹ *ᵥ v with hx
  have hAx : A *ᵥ x = v := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hAdet, Matrix.one_mulVec]
  -- the three scalars
  set N : ℂ := star v ⬝ᵥ v with hN
  set P : ℂ := star v ⬝ᵥ (A⁻¹ *ᵥ v) with hP
  set Qv : ℂ := star v ⬝ᵥ (A *ᵥ v) with hQv
  have h1 : star x ⬝ᵥ (A *ᵥ v) = N := by
    rw [Matrix.dotProduct_mulVec, ← hAh, ← Matrix.star_mulVec, hAx]
  have h2 : star x ⬝ᵥ v = P := by
    rw [hx, Matrix.star_mulVec, hAih, ← Matrix.dotProduct_mulVec]
  have hpos := hA.posSemidef.dotProduct_mulVec_nonneg (x - ((c⁻¹ : ℝ) : ℂ) • v)
  have hexp : star (x - ((c⁻¹ : ℝ) : ℂ) • v) ⬝ᵥ (A *ᵥ (x - ((c⁻¹ : ℝ) : ℂ) • v)) =
      P - ((c⁻¹ : ℝ) : ℂ) * N - ((c⁻¹ : ℝ) : ℂ) * N + ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * Qv := by
    have hs : star (x - ((c⁻¹ : ℝ) : ℂ) • v) = star x - ((c⁻¹ : ℝ) : ℂ) • star v := by
      funext i
      simp
    rw [hs]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hAx, h1, h2, ← hN, ← hQv]
    ring
  rw [hexp] at hpos
  have hcmp := hAc.dotProduct_mulVec_nonneg v
  have hcmp' : star v ⬝ᵥ ((((c : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A) *ᵥ v) =
      ((c : ℝ) : ℂ) * N - Qv := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
  rw [hcmp'] at hcmp
  have hci : (0 : ℂ) ≤ ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (by positivity)
  have hsum := add_nonneg hpos (mul_nonneg hci hcmp)
  have hcc : ((c⁻¹ : ℝ) : ℂ) * ((c : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc.ne']
    simp
  have hfin : star v ⬝ᵥ ((A⁻¹ - ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v) =
      P - ((c⁻¹ : ℝ) : ℂ) * N - ((c⁻¹ : ℝ) : ℂ) * N + ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * Qv +
        ((c⁻¹ : ℝ) : ℂ) * ((c⁻¹ : ℝ) : ℂ) * (((c : ℝ) : ℂ) * N - Qv) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    linear_combination (-(((c⁻¹ : ℝ) : ℂ)) * N) * hcc
  rw [hfin]
  exact hsum

/-- The real `2n × 2n` form of a positive semidefinite complex matrix is positive semidefinite. -/
private lemma realify_posSemidef {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.PosSemidef) :
    (Matrix.fromBlocks (H.map Complex.re) (-(H.map Complex.im)) (H.map Complex.im)
      (H.map Complex.re) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).PosSemidef := by
  have hsym : ∀ j k, H k j = star (H j k) := by
    intro j k
    have := congrFun (congrFun hH.isHermitian.eq j) k
    rw [Matrix.conjTranspose_apply] at this
    rw [← this, star_star]
  have hre : ∀ j k, (H k j).re = (H j k).re := fun j k => by rw [hsym j k]; simp
  have him : ∀ j k, (H k j).im = -(H j k).im := fun j k => by rw [hsym j k]; simp
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.fromBlocks_transpose]
    congr 1
    · ext j k; simp [hre k j]
    · ext j k; simp [him k j]
    · ext j k; simp [him k j]
    · ext j k; simp [hre k j]
  · -- the quadratic form is `Re (v† H v)` for `v = a + i b`
    set v : Fin n → ℂ := fun j => (x (Sum.inl j) : ℂ) + Complex.I * (x (Sum.inr j) : ℂ) with hv
    have hnn := hH.dotProduct_mulVec_nonneg v
    have hval : star x ⬝ᵥ ((Matrix.fromBlocks (H.map Complex.re) (-(H.map Complex.im))
        (H.map Complex.im) (H.map Complex.re) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *ᵥ x) =
        (star v ⬝ᵥ (H *ᵥ v)).re := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.map_apply, Matrix.neg_apply, Pi.star_apply, star_trivial, Complex.re_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hv, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
      ring
    rw [hval]
    exact (Complex.nonneg_iff.mp hnn).1


/-- A passive Gaussian state is a Gaussian state whose covariance matrix satisfies `Σ ⪰ ½·1`: it is
`det(1 − R)Γ(R)` for a fugacity matrix `0 ⪯ R ≺ 1`, and its covariance matrix is the real form of
`½(1 + R)(1 − R)⁻¹ = (1 − R)⁻¹ − ½ ⪰ ½`. -/
private lemma passive_classical {n : ℕ} (ρ : State (Occupation (Fin n))) (hρ : IsPassive ρ) :
    ∃ (μ : Fin n ⊕ Fin n → ℝ) (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
      IsGaussianState ρ μ S ∧
        (S - (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosSemidef := by
  obtain ⟨R, hR, hR1, hco⟩ := passive_gaussian_fugacity ρ hρ
  obtain ⟨ρ₀, hρ₀, hG⟩ := fugacity_isGaussianState R hR hR1
  refine ⟨0, (1 / 2 : ℝ) • Matrix.fromBlocks (((1 + R) * (1 - R)⁻¹).map Complex.re)
    (-(((1 + R) * (1 - R)⁻¹).map Complex.im)) (((1 + R) * (1 - R)⁻¹).map Complex.im)
    (((1 + R) * (1 - R)⁻¹).map Complex.re), ?_, ?_⟩
  · unfold IsGaussianState at hG ⊢
    rw [hco, ← hρ₀]
    exact hG
  · -- `(1 − R)⁻¹ ⪰ 1`
    have hunit : IsUnit (1 - R).det := (Matrix.isUnit_iff_isUnit_det _).mp hR1.isUnit
    have hAc : ((((1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - R)).PosSemidef := by
      have e : (((1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - R) = R := by
        rw [Complex.ofReal_one, one_smul]
        abel
      rw [e]
      exact hR
    have hinv := inv_ge (1 - R) hR1 1 one_pos hAc
    -- `C − 1 = 2((1 − R)⁻¹ − 1)`
    have hCeq : (1 + R) * (1 - R)⁻¹ = (2 : ℂ) • (1 - R)⁻¹ - 1 := by
      have h1 : (1 + R) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (1 - R) := by
        rw [two_smul]; abel
      rw [h1, Matrix.sub_mul, Matrix.mul_nonsing_inv _ hunit, Matrix.smul_mul, Matrix.one_mul]
    set C : Matrix (Fin n) (Fin n) ℂ := (1 + R) * (1 - R)⁻¹ with hCdef
    have hCpsd : (C - (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
      have e : C - (1 : Matrix (Fin n) (Fin n) ℂ) =
          ((2 : ℝ) : ℂ) • ((1 - R)⁻¹ - (((1 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
        rw [hCeq]
        ext a b
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        push_cast
        ring
      rw [e]
      exact hinv.smul (Complex.zero_le_real.mpr (by norm_num))
    have hreal := realify_posSemidef _ hCpsd
    have e : (1 / 2 : ℝ) • Matrix.fromBlocks (C.map Complex.re) (-(C.map Complex.im))
          (C.map Complex.im) (C.map Complex.re) -
        (1 / 2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
        (1 / 2 : ℝ) • Matrix.fromBlocks
          ((C - (1 : Matrix (Fin n) (Fin n) ℂ)).map Complex.re)
          (-((C - (1 : Matrix (Fin n) (Fin n) ℂ)).map Complex.im))
          ((C - (1 : Matrix (Fin n) (Fin n) ℂ)).map Complex.im)
          ((C - (1 : Matrix (Fin n) (Fin n) ℂ)).map Complex.re) := by
      ext a b
      rcases a with a | a <;> rcases b with b | b <;>
        by_cases hab : a = b <;>
        simp [hab] <;> ring
    rw [e]
    exact hreal.smul (by norm_num)

theorem passive_covariance_lower {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hp : IsPassive ρ) (hg : IsGaussianState ρ μ S) :
    (S - (1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosSemidef := by
  obtain ⟨ν, T, ht, hbound⟩ := passive_classical ρ hp
  have e := (eq_207 ρ μ S hg).symm.trans (eq_207 ρ ν T ht)
  obtain ⟨hs, hT, -⟩ := BosonicResources.gaussian_overlap ρ ρ μ ν S T hg ht
  have hI : ((1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosDef := Matrix.PosDef.one.smul (by norm_num)
  suffices S = T by simpa [this] using hbound
  ext i j
  have hs' := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 μ) (hs.add hI).posSemidef i j
  have ht' := covariance_eval_multivariateGaussian (μ := WithLp.toLp 2 ν) (hT.add hI).posSemidef i j
  rw [e, ht'] at hs'
  simp only [Matrix.add_apply] at hs'; linarith
end
end

section
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize NuclearExpansion IsDensity)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.RealRegisters (Hilbert)
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open scoped ENNReal Matrix

noncomputable section

/-- `NucRep X w`: the matrix `X` is a sum `∑ₐ |Lₐ⟩⟨Rₐ|` over a countable index set, with total weight
`∑ₐ ‖Lₐ‖‖Rₐ‖ = w`. -/
private def NucRep {I : Type} (X : Matrix I I ℂ) (w : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (L R : ι → Hilbert I),
    HasSum (fun a => ‖L a‖ * ‖R a‖) w ∧ ∀ i j, HasSum (fun a => L a i * star (R a j)) (X i j)

/-- A representation of weight `w` bounds the trace size by `w`: re-index it by `ℕ`. -/
private lemma rep_traceSize {I : Type} {X : Matrix I I ℂ} {w : ℝ} (h : NucRep X w) :
    traceSize X ≤ ENNReal.ofReal w := by
  obtain ⟨ι, hι, L, R, hw, hX⟩ := h
  obtain ⟨g, hg⟩ := exists_injective_nat ι
  have key1 : (fun n => ‖Function.extend g L 0 n‖ * ‖Function.extend g R 0 n‖) =
      Function.extend g (fun a => ‖L a‖ * ‖R a‖) 0 := by
    funext n
    by_cases hn : ∃ a, g a = n
    · obtain ⟨a, rfl⟩ := hn
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  have key2 : ∀ i j, (fun n => (Function.extend g L 0 n) i * star ((Function.extend g R 0 n) j)) =
      Function.extend g (fun a => L a i * star (R a j)) 0 := by
    intro i j
    funext n
    by_cases hn : ∃ a, g a = n
    · obtain ⟨a, rfl⟩ := hn
      simp [hg.extend_apply]
    · simp [Function.extend_apply' _ _ _ hn]
  let e : NuclearExpansion X :=
    { left := Function.extend g L 0
      right := Function.extend g R 0
      summable := by
        rw [key1]
        exact (summable_extend_zero hg).mpr hw.summable
      coefficients := by
        intro i j
        rw [key2 i j, tsum_extend_zero hg]
        exact (hX i j).tsum_eq.symm }
  refine (iInf_le _ e).trans (le_of_eq ?_)
  congr 1
  show ∑' n, ‖Function.extend g L 0 n‖ * ‖Function.extend g R 0 n‖ = w
  rw [key1, tsum_extend_zero hg]
  exact hw.tsum_eq

/-- A nuclear expansion is a representation with the same weight. -/
private lemma rep_of_expansion {I : Type} {X : Matrix I I ℂ} (e : NuclearExpansion X) :
    NucRep X (∑' n, ‖e.left n‖ * ‖e.right n‖) := by
  refine ⟨ℕ, inferInstance, e.left, e.right, e.summable.hasSum, fun i j => ?_⟩
  rw [e.coefficients i j]
  have h : Summable fun a => e.left a i * star (e.right a j) := by
    refine Summable.of_norm_bounded e.summable fun a => ?_
    rw [norm_mul, norm_star]
    exact mul_le_mul (lp.norm_apply_le_norm (by norm_num) (e.left a) i)
      (lp.norm_apply_le_norm (by norm_num) (e.right a) j) (norm_nonneg _) (norm_nonneg _)
  exact h.hasSum

private lemma rep_neg {I : Type} {X : Matrix I I ℂ} {w : ℝ} (hX : NucRep X w) : NucRep (-X) w := by
  obtain ⟨ι, hι, L, R, hw, hX⟩ := hX
  refine ⟨ι, hι, fun a => -L a, R, ?_, fun i j => ?_⟩
  · simpa using hw
  · have h := (hX i j).neg
    simpa [neg_mul] using h

/-- Symmetry of the trace norm under negation. -/
private lemma traceSize_neg {I : Type} (X : Matrix I I ℂ) : traceSize (-X) = traceSize X := by
  have key : ∀ Y : Matrix I I ℂ, traceSize (-Y) ≤ traceSize Y := by
    intro Y
    show traceSize (-Y) ≤ ⨅ e : NuclearExpansion Y, ENNReal.ofReal (∑' n, ‖e.left n‖ * ‖e.right n‖)
    exact le_iInf fun e => rep_traceSize (rep_neg (rep_of_expansion e))
  refine le_antisymm (key X) ?_
  have h := key (-X)
  rwa [neg_neg] at h

private lemma traceDist_comm' {I : Type} (A B : Matrix I I ℂ) : traceDist A B = traceDist B A := by
  unfold traceDist
  rw [← neg_sub B A, traceSize_neg]

/-! ### Trace-distance balls -/

/-- Closed trace-distance balls around a state are Borel sets of the trace-norm topology. -/
private lemma measurableSet_traceBall {I : Type} (ρ : State I) (ε : ℝ) (hε : 0 ≤ ε) :
    MeasurableSet {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} := by
  have e : {σ : State I | traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε} =
      ⋂ k : ℕ, {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} := by
    ext σ
    rw [Set.mem_iInter]
    show traceDist σ.coefficients ρ.coefficients ≤ ENNReal.ofReal ε ↔
      ∀ k : ℕ, traceSize (σ.coefficients - ρ.coefficients) <
        ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))
    unfold traceDist
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    have h2 : ENNReal.ofReal ε * 2 = ENNReal.ofReal (2 * ε) := by
      rw [mul_comm 2 ε, ENNReal.ofReal_mul hε]
      simp
    rw [h2]
    constructor
    · intro h k
      refine h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_)
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · intro h
      refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < δ by exact_mod_cast hδ)
      refine (h k).le.trans ?_
      have h3 : ENNReal.ofReal (2 * ε) + (δ : ℝ≥0∞) = ENNReal.ofReal (2 * ε + δ) := by
        rw [ENNReal.ofReal_add (by positivity) δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [h3]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [e]
  refine MeasurableSet.iInter fun k => ?_
  have ho : IsOpen {σ : State I | traceSize (σ.coefficients - ρ.coefficients) <
      ENNReal.ofReal (2 * ε + 1 / ((k : ℝ) + 1))} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨ρ, 2 * ε + 1 / ((k : ℝ) + 1), by positivity, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom ho

/-- Relabel a POVM by a measurable deterministic function. -/
private def relabelPOVM {I O L : Type} [DecidableEq I] [MeasurableSpace O] [MeasurableSpace L]
    (P : FockPOVM I O) (f : O → L) (hf : Measurable f) : FockPOVM I L where
  effect B := P.effect (f ⁻¹' B)
  effect_form B hB := P.effect_form _ (hf hB)
  effect_univ := by simpa using P.effect_univ
  law A := (P.law A).map f
  law_prob A hA := by
    have := P.law_prob A hA
    exact Measure.isProbabilityMeasure_map hf.aemeasurable
  law_born A hA B hB := by
    rw [Measure.map_apply hf hB]
    exact P.law_born A hA _ (hf hB)

/-- A point in one of finitely many disjoint measurable sets decodes to its unique label.
Points outside their union receive a fixed default label. -/
private lemma measurableDecoder {O : Type} [MeasurableSpace O] {M : ℕ} (hM : 0 < M)
    (B : Fin M → Set O) (hB : ∀ a, MeasurableSet (B a))
    (hdis : ∀ a b, a ≠ b → Disjoint (B a) (B b)) :
    ∃ f : O → Fin M, Measurable f ∧ ∀ a x, x ∈ B a → f x = a := by
  classical
  let flags (x : O) (a : Fin M) : Bool := if x ∈ B a then true else false
  have hflags : Measurable flags := by
    apply measurable_pi_lambda
    intro a
    exact Measurable.ite (hB a) measurable_const measurable_const
  let select (z : Fin M → Bool) : Fin M :=
    if hz : ∃ a, z a = true then hz.choose else ⟨0, hM⟩
  refine ⟨select ∘ flags, (measurable_of_countable select).comp hflags, ?_⟩
  intro a x hx
  have hz : ∃ j, flags x j = true := ⟨a, by simp [flags, hx]⟩
  change select (flags x) = a
  rw [show select (flags x) = hz.choose by simp [select, hz]]
  by_contra hne
  have hj : x ∈ B hz.choose := by simpa [flags] using hz.choose_spec
  exact Set.disjoint_left.mp (hdis _ _ hne) hj hx

/-- Finite decoding of state-valued classical POVMs before applying Wigner simulation. -/
private theorem finiteWignerDecoder {n N M : ℕ} (hM : 0 < M) (ε : ℝ) (hε : 0 ≤ ε)
    (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n))))
    (hP : IsClassical P) (ρ : Fin M → State (Occupation (Fin n)))
    (S : Fin M → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
    (hp : ∀ a, IsPassive (ρ a)) (hG : ∀ a, IsGaussianState (ρ a) 0 (S a))
    (hsep : ∀ a b, a ≠ b → ENNReal.ofReal ε + ENNReal.ofReal ε <
      traceDist (ρ a).coefficients (ρ b).coefficients)
    (hgood : ∀ a, ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P (ρ a) ε) :
    ∃ κ : Kernel (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) (Fin M),
      IsMarkovKernel κ ∧ ∀ a, ENNReal.ofReal (2 / 3) ≤
        ((Measure.pi fun _ : Fin N => multivariateGaussian 0 (S a)).bind κ) {a} := by
  let B (a : Fin M) := {σ : State (Occupation (Fin n)) |
    traceDist σ.coefficients (ρ a).coefficients ≤ ENNReal.ofReal ε}
  have hdis : ∀ a b, a ≠ b → Disjoint (B a) (B b) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro σ ha hb
    have htri := traceDist_triangle (ρ a).coefficients σ.coefficients (ρ b).coefficients
    rw [traceDist_comm' (ρ a).coefficients σ.coefficients] at htri
    exact (hsep a b hab).not_ge (htri.trans (add_le_add ha hb))
  obtain ⟨f, hf, hdec⟩ := measurableDecoder hM B (fun a => measurableSet_traceBall (ρ a) ε hε) hdis
  let P' := relabelPOVM P f hf
  have hP' : IsClassical P' := fun T hT => hP _ (hf hT)
  let : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  obtain ⟨κ, hκ, hsim⟩ := WignerFinite.classical_gaussian_finite P' hP'
  refine ⟨κ, hκ, fun a => ?_⟩
  have hlaw := hsim (ρ a) 0 (S a) (hG a) (passive_covariance_lower (ρ a) 0 (S a) (hp a) (hG a)) a
  change ((P.law (WildeQIT.Schumacher.tensorPow N (ρ a).coefficients)).map f) {a} =
      ((Measure.pi fun _ : Fin N => multivariateGaussian 0 (S a)).bind κ) {a} at hlaw
  rw [← hlaw, Measure.map_apply hf (measurableSet_singleton _)]
  apply (hgood a).trans (measure_mono ?_)
  intro σ hσ
  exact hdec a σ hσ
private theorem sample_lower_of_kl {n N M : ℕ} {A B ε W : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hε : 0 < ε) (hW : 0 < W)
    (hM : 8 ≤ M) (hn : 0 < n) (hsize : A * (n : ℝ)^2 ≤ Real.log M)
    (htest : ENNReal.ofReal ((2/3) * Real.log M - Real.log 2) ≤
      (N : ℝ≥0∞) * ENNReal.ofReal (B * ε^2 / (W * n))) :
    (A / (3 * B)) * (W * (n : ℝ)^3 / ε^2) ≤ N := by
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlogs : 3 * Real.log 2 ≤ Real.log M := by
    have h8 : (2 : ℝ)^3 ≤ M := by norm_num; exact_mod_cast hM
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by positivity : 0 < (2 : ℝ)^3) h8)
  have htest' : (2/3) * Real.log M - Real.log 2 ≤
      (N : ℝ) * (B * ε^2 / (W * n)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg N)]
    simpa using htest
  have hl : A * (n : ℝ)^2 ≤ 3 * ((N : ℝ) * (B * ε^2 / (W * n))) := by
    linarith only [htest', hlogs, hsize]
  have hden : 0 < W * (n : ℝ) := mul_pos hW hnr
  have ha : A * (n : ℝ)^2 * (W * n) ≤ 3 * (N : ℝ) * (B * ε^2) := by
    apply (le_div_iff₀ hden).mp
    calc A * (n : ℝ)^2 ≤ _ := hl
         _ = _ := by ring
  calc
    (A / (3 * B)) * (W * (n : ℝ)^3 / ε^2) =
        (A * (n : ℝ)^2 * (W * n)) / (3 * B * ε^2) := by field_simp
    _ ≤ (N : ℝ) := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [ha])

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ E₀ : ℝ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 36 →
      ∀ (N : ℕ) (P : FockPOVM (Fin N → Occupation (Fin n)) (State (Occupation (Fin n)))),
        IsClassical P →
        (∀ (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
            (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ),
          IsPassive ρ → IsGaussianState ρ μ S →
          (E₀ • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) - S).PosSemidef →
          ENNReal.ofReal (2 / 3) ≤ collectiveSuccess P ρ ε) →
        c * ((n : ℝ) ^ 3 / ε ^ 2) ≤ N := by
  obtain ⟨A, hA, B, hB, n₀, hpack⟩ := passive_wigner_packing
  refine ⟨A / (3 * B), by positivity, 1, max n₀ 1, ?_⟩
  intro n hn ε hε hεmax N P hP hsucc
  have hn₀ : n₀ ≤ n := (le_max_left _ _).trans hn
  have hnpos : 0 < n := (le_max_right _ _).trans hn
  obtain ⟨M, hM, hcard, ρ, S, hstate, hsep, hkl⟩ := hpack n hn₀ ε hε hεmax
  have hMpos : 0 < M := by omega
  obtain ⟨κ, hκ, hdec⟩ := finiteWignerDecoder hMpos ε hε.le P hP ρ S
    (fun a => (hstate a).1) (fun a => (hstate a).2.1) hsep (fun a => hsucc (ρ a) 0 (S a)
      (hstate a).1 (hstate a).2.1 (by simpa using (hstate a).2.2))
  let Q (a : Fin M) := multivariateGaussian 0 (S a)
  let base : Fin M := ⟨0, hMpos⟩
  have htest := StatisticalLearning.iid_packing_kl_converse hMpos N Q (Q base) κ
    (fun a : Fin M => {a}) (fun a => measurableSet_singleton a)
    (fun _ _ hab => Set.disjoint_singleton.mpr hab)
    (2 / 3) (B * ε ^ 2 / n) (fun a => hkl a base) hdec
  simpa using sample_lower_of_kl (W := 1) hA hB hε one_pos hM hnpos hcard
    (by simpa using htest)
end
end
