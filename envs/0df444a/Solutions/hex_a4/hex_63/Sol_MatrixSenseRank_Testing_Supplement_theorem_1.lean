-- Prove2me | solution 1 for MatrixSenseRank.Testing.Supplement.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:56:01.231168+00:00
-- url     : https://prove2.me/submissions/5c734d09-69fb-4259-9851-f6cb1020ed94

import Mathlib
import Definitions.hex_97.hex_76.Def_MatrixSenseRank_Testing_Supplement_Priors
import Definitions.hex_ba.hex_46.Def_MatrixSenseRank_Testing_Supplement_Divergences
import Theorems.hex_84.hex_76.Thm_MatrixSenseRank_Testing_Supplement_lemma_7
import Theorems.hex_97.hex_17.Thm_MatrixSenseRank_Testing_Supplement_lemma_8
import Theorems.hex_1d.hex_df.Thm_MatrixSenseRank_Testing_Supplement_lemma_9

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

namespace MatrixSenseRank.Testing.Supplement.Dev.LB

instance matSecondCountable (n m : ℕ) : SecondCountableTopology (Mat n m) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin m → ℝ))

instance matMetrizable (n m : ℕ) : TopologicalSpace.PseudoMetrizableSpace (Mat n m) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin n → Fin m → ℝ))

/-- Standard Gaussian vector law. -/
noncomputable abbrev gam (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

lemma coordinateLaw_eq (n : ℕ) : coordinateLaw (gaussianReal 0 1) n = gam n := rfl

lemma measurable_entry {n m : ℕ} (i : Fin n) (j : Fin m) :
    Measurable (fun X : Mat n m => X i j) :=
  (continuous_id.matrix_elem i j).measurable

lemma measurable_matOf {n m : ℕ} :
    Measurable (fun f : Fin n → Fin m → ℝ => (Matrix.of f : Mat n m)) := by
  have hc : Continuous (Matrix.of : (Fin n → Fin m → ℝ) → Mat n m) := continuous_id
  exact hc.measurable

instance fullGaussian_prob (n m : ℕ) : IsProbabilityMeasure (fullGaussian n m) := by
  unfold fullGaussian coordinateLaw
  exact Measure.isProbabilityMeasure_map measurable_matOf.aemeasurable

lemma measurable_frob {n m : ℕ} {α : Type*} [MeasurableSpace α] {f g : α → Mat n m}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => frobeniusInner (f a) (g a)) := by
  unfold frobeniusInner
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact ((measurable_entry i j).comp hf).mul ((measurable_entry i j).comp hg)

/-! ### Gaussian tilting -/

/-! ### Sphere integral -/

lemma ae_sumsq_pos (m : ℕ) (hm : 0 < m) : ∀ᵐ b ∂gam m, 0 < ∑ i, b i ^ 2 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h := Measure.pi_hyperplane (fun _ : Fin m => gaussianReal 0 1) ⟨0, hm⟩ 0
  have h' : ∀ᵐ b ∂gam m, b ⟨0, hm⟩ ≠ 0 := by
    rw [ae_iff]
    simpa [gam] using h
  filter_upwards [h'] with b hb
  refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨⟨0, hm⟩, Finset.mem_univ _, ?_⟩
  positivity

def dot {n : ℕ} (u v : Fin n → ℝ) : ℝ := ∑ i, u i * v i

/-! ### Rotations -/

/-! ### Almost sure facts about Gram–Schmidt -/

variable {n : ℕ}

lemma dot_self_unit (g : Fin n → ℝ) (hg : g ≠ 0) :
    dot (unitDirection g) (unitDirection g) = 1 := by
  have hpos : 0 < ∑ i, g i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hg
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    have : g i ≠ 0 := by simpa using hi
    positivity
  have h2 : vectorNorm g ^ 2 = ∑ i, g i ^ 2 := by
    unfold vectorNorm; rw [Real.sq_sqrt hpos.le]
  have h3 : dot (unitDirection g) (unitDirection g) = (∑ i, g i ^ 2) / vectorNorm g ^ 2 := by
    unfold dot unitDirection
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h3, h2, div_self hpos.ne']

lemma ae_ne_zero (hn : 1 ≤ n) : ∀ᵐ g ∂gam n, g ≠ 0 := by
  filter_upwards [ae_sumsq_pos n hn] with g hg
  rintro rfl
  simp at hg

lemma measurable_unitDirection : Measurable (unitDirection (n := n)) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold unitDirection vectorNorm; fun_prop

lemma measurable_secondDirection :
    Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => secondDirection p.1 p.2) := by
  refine measurable_unitDirection.comp (measurable_pi_iff.mpr fun i => ?_)
  have hu1 : ∀ j, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => unitDirection p.1 j) :=
    fun j => (measurable_pi_apply j).comp (measurable_unitDirection.comp measurable_fst)
  have h2 : ∀ j, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 j) :=
    fun j => (measurable_pi_apply j).comp measurable_snd
  exact (h2 i).sub ((Finset.measurable_sum _ fun j _ => (hu1 j).mul (h2 j)).mul (hu1 i))

lemma measurable_matrix {α : Type*} [MeasurableSpace α] {m k : ℕ} (f : α → Mat m k)
    (hf : ∀ i j, Measurable (fun a => f a i j)) : Measurable f := by
  have : Measurable (fun a => (Matrix.of (fun i j => f a i j) : Mat m k)) :=
    measurable_matOf.comp (measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => hf i j)
  exact this

/-! ### One-sample second moment of the likelihood ratio -/

attribute [local irreducible] fullGaussian frobeniusInner gaussianPDFReal gaussianReal

/-- The one-sample likelihood ratio. -/
noncomputable def lr (η : ℝ) (A : Mat n n) (x : Observation n n) : ℝ≥0∞ :=
  ENNReal.ofReal (gaussianPDFReal (frobeniusInner A x.1) (η ^ 2).toNNReal x.2 /
    gaussianPDFReal 0 (1 + η ^ 2).toNNReal x.2)

noncomputable def nullOne (n : ℕ) (η : ℝ) : Measure (Observation n n) :=
  (fullGaussian n n).prod (gaussianReal 0 (1 + η ^ 2).toNNReal)

noncomputable def altOne (η : ℝ) (A : Mat n n) : Measure (Observation n n) :=
  Measure.map (fun p : Mat n n × ℝ => (p.1, frobeniusInner A p.1 + η * p.2))
    ((fullGaussian n n).prod (gaussianReal 0 1))

instance nullOne_prob (η : ℝ) : IsProbabilityMeasure (nullOne n η) := by
  unfold nullOne; infer_instance

lemma measurable_altOne_map (η : ℝ) (A : Mat n n) :
    Measurable (fun p : Mat n n × ℝ => (p.1, frobeniusInner A p.1 + η * p.2)) :=
  measurable_fst.prodMk ((measurable_frob measurable_const measurable_fst).add
    (measurable_snd.const_mul η))

instance altOne_prob (η : ℝ) (A : Mat n n) : IsProbabilityMeasure (altOne η A) :=
  Measure.isProbabilityMeasure_map (measurable_altOne_map η A).aemeasurable

/-! ### Product measures with densities -/

/-! ### The smoothed second-moment inequality -/

attribute [local irreducible] lr nullOne altOne

/-! ### Removing the smoothing -/

/-! ### From the variational inequality to chi-square -/

/-! ### Identification of the two experiments -/

lemma measurable_priorMap {n T : ℕ} :
    Measurable (fun p : Mat n n × (Fin T → Mat n n) =>
      fun t => (p.2 t, frobeniusInner p.1 (p.2 t))) := by
  refine measurable_pi_iff.mpr fun t => ?_
  have h : Measurable (fun p : Mat n n × (Fin T → Mat n n) => p.2 t) :=
    (measurable_pi_apply t).comp measurable_snd
  exact h.prodMk (measurable_frob measurable_fst h)

instance priorSamples_prob {n : ℕ} (prior : Measure (Mat n n)) [IsProbabilityMeasure prior]
    (T : ℕ) : IsProbabilityMeasure (priorSamples prior T) :=
  Measure.isProbabilityMeasure_map measurable_priorMap.aemeasurable

instance nullSamples_prob (n T : ℕ) : IsProbabilityMeasure (nullSamples n T) := by
  unfold nullSamples; infer_instance

end MatrixSenseRank.Testing.Supplement.Dev.LB
end

section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace MatrixSenseRank.Testing.Supplement.Dev.T1

open MatrixSenseRank.Testing.Supplement.Dev.LB

/-- A bounded test separates two laws by at most the root of the chi-square divergence. -/
lemma chi_gap {α : Type} [MeasurableSpace α] (P Q : Measure α) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (c : ℝ) (hc : 0 ≤ c) (h : chiSquared P Q ≤ ENNReal.ofReal c)
    (φ : α → ℝ) (hφ : Measurable φ) (h0 : ∀ x, 0 ≤ φ x) (h1 : ∀ x, φ x ≤ 1) :
    |(∫ x, φ x ∂P) - ∫ x, φ x ∂Q| ≤ Real.sqrt c := by
  have hac : P ≪ Q := by
    by_contra hn
    unfold chiSquared at h
    rw [if_neg hn] at h
    exact absurd (lt_of_le_of_lt h ENNReal.ofReal_lt_top) (lt_irrefl _)
  unfold chiSquared at h
  rw [if_pos hac] at h
  set r : α → ℝ := fun x => (P.rnDeriv Q x).toReal with hr
  have hrm : Measurable r := (Measure.measurable_rnDeriv P Q).ennreal_toReal
  have hri : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hsm : Measurable (fun x => (r x - 1) ^ 2) := (hrm.sub measurable_const).pow_const 2
  have hsi : Integrable (fun x => (r x - 1) ^ 2) Q := by
    refine ⟨hsm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]
    exact lt_of_le_of_lt h ENNReal.ofReal_lt_top
  have hsq : ∫ x, (r x - 1) ^ 2 ∂Q ≤ c := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsi (ae_of_all _ fun x => sq_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hc).mp h
  have hai : Integrable (fun x => |r x - 1|) Q := (hri.sub (integrable_const 1)).abs
  set a := ∫ x, |r x - 1| ∂Q with ha
  have ha0 : 0 ≤ a := integral_nonneg fun x => abs_nonneg _
  have hcs : a ^ 2 ≤ ∫ x, (r x - 1) ^ 2 ∂Q := by
    have h2 : 0 ≤ ∫ x, (|r x - 1| - a) ^ 2 ∂Q := integral_nonneg fun x => sq_nonneg _
    have e : (fun x => (|r x - 1| - a) ^ 2)
        = fun x => (r x - 1) ^ 2 - 2 * a * |r x - 1| + a ^ 2 := by
      funext x
      rw [← sq_abs (r x - 1)]
      ring
    have i1 : Integrable (fun x => (r x - 1) ^ 2 - 2 * a * |r x - 1|) Q :=
      hsi.sub (hai.const_mul _)
    rw [e, integral_add i1 (integrable_const _), integral_sub hsi (hai.const_mul _),
      integral_const_mul, ← ha, integral_const, probReal_univ, one_smul] at h2
    nlinarith
  have hφn : ∀ x, ‖φ x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x
  have hφi : Integrable φ Q := Integrable.of_bound hφ.aestronglyMeasurable 1 (ae_of_all _ hφn)
  have hrφ : Integrable (fun x => r x * φ x) Q :=
    hri.mul_bdd (c := 1) hφ.aestronglyMeasurable (ae_of_all _ hφn)
  have hP : ∫ x, φ x ∂P = ∫ x, r x * φ x ∂Q := by
    rw [← integral_rnDeriv_smul hac (f := φ)]
    rfl
  rw [hP, ← integral_sub hrφ hφi]
  have hle : |∫ x, (r x * φ x - φ x) ∂Q| ≤ a := by
    refine abs_integral_le_integral_abs.trans (integral_mono (hrφ.sub hφi).abs hai fun x => ?_)
    show |r x * φ x - φ x| ≤ |r x - 1|
    have e : r x * φ x - φ x = (r x - 1) * φ x := by ring
    rw [e, abs_mul, abs_of_nonneg (h0 x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (h1 x)
  refine hle.trans ?_
  exact Real.le_sqrt_of_sq_le (hcs.trans hsq)

variable {n T : ℕ}

def smap (p : Mat n n × (Fin T → Mat n n)) : Fin T → Observation n n :=
  fun t => (p.2 t, frobeniusInner p.1 (p.2 t))

lemma measurable_smap : Measurable (smap (n := n) (T := T)) := measurable_priorMap

lemma obs_law (A : Mat n n) :
    fullObservationLaw 0 A
      = Measure.map (fun X => (X, frobeniusInner A X)) (fullGaussian n n) := by
  have h0 : noiseLaw 0 = Measure.dirac 0 := by
    have hz : (NNReal.mk ((0:ℝ) ^ 2) (sq_nonneg 0)) = 0 := NNReal.eq (by norm_num)
    have : noiseLaw 0 = gaussianReal 0 (0 : NNReal) := congrArg (gaussianReal 0) hz
    rw [this, gaussianReal_zero_var]
  unfold fullObservationLaw
  have hm : Measurable (fun p : Mat n n × ℝ => (p.1, frobeniusInner A p.1 + p.2)) :=
    measurable_fst.prodMk ((measurable_frob measurable_const measurable_fst).add measurable_snd)
  rw [h0, Measure.prod_dirac, Measure.map_map hm measurable_prodMk_right]
  congr 1
  funext X
  simp

noncomputable def G (test : StatisticalTest (Observation n n) T) (A : Mat n n) : ℝ :=
  ∫ X, test.accept (smap (A, X)) ∂Measure.pi (fun _ : Fin T => fullGaussian n n)

lemma measurable_accept (test : StatisticalTest (Observation n n) T) :
    Measurable test.accept := by
  unfold StatisticalTest.accept
  exact (test.val.measurable_coe (measurableSet_singleton true)).ennreal_toReal

lemma accept_nonneg (test : StatisticalTest (Observation n n) T) (s) : 0 ≤ test.accept s :=
  ENNReal.toReal_nonneg

lemma accept_le_one (test : StatisticalTest (Observation n n) T) (s) : test.accept s ≤ 1 := by
  have : IsMarkovKernel test.val := test.property
  unfold StatisticalTest.accept
  have h : test.val s {true} ≤ 1 := prob_le_one
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top h

lemma acceptance_eq (test : StatisticalTest (Observation n n) T) (A : Mat n n) :
    acceptance test (fullObservationLaw 0 A) = G test A := by
  have hm : Measurable (fun X : Mat n n => (X, frobeniusInner A X)) :=
    measurable_id.prodMk (measurable_frob measurable_const measurable_id)
  have : IsProbabilityMeasure (Measure.map (fun X => (X, frobeniusInner A X))
      (fullGaussian n n)) := Measure.isProbabilityMeasure_map hm.aemeasurable
  unfold acceptance G
  rw [obs_law, ← Measure.pi_map_pi (μ := fun _ : Fin T => fullGaussian n n)
    (f := fun _ => fun X : Mat n n => (X, frobeniusInner A X)) (fun _ => hm.aemeasurable)]
  rw [integral_map _ (measurable_accept test).aestronglyMeasurable]
  · rfl
  · exact (measurable_pi_iff.mpr fun t => hm.comp (measurable_pi_apply t)).aemeasurable

lemma measurable_G (test : StatisticalTest (Observation n n) T) : Measurable (G test) := by
  have h : Measurable (fun p : Mat n n × (Fin T → Mat n n) => test.accept (smap p)) :=
    (measurable_accept test).comp measurable_smap
  exact (h.stronglyMeasurable.integral_prod_right'
    (ν := Measure.pi (fun _ : Fin T => fullGaussian n n))).measurable

lemma G_bounds (test : StatisticalTest (Observation n n) T) (A : Mat n n) :
    0 ≤ G test A ∧ G test A ≤ 1 := by
  refine ⟨integral_nonneg fun X => accept_nonneg _ _, ?_⟩
  have h := integral_mono_of_nonneg (μ := Measure.pi (fun _ : Fin T => fullGaussian n n))
    (ae_of_all _ fun X => accept_nonneg test (smap (A, X))) (integrable_const (1:ℝ))
    (ae_of_all _ fun X => accept_le_one test (smap (A, X)))
  simpa [G] using h

lemma integral_priorSamples (test : StatisticalTest (Observation n n) T)
    (prior : Measure (Mat n n)) [IsProbabilityMeasure prior] :
    ∫ s, test.accept s ∂priorSamples prior T = ∫ A, G test A ∂prior := by
  have h : Measurable (fun p : Mat n n × (Fin T → Mat n n) => test.accept (smap p)) :=
    (measurable_accept test).comp measurable_smap
  have hi : Integrable (fun p : Mat n n × (Fin T → Mat n n) => test.accept (smap p))
      (prior.prod (Measure.pi (fun _ : Fin T => fullGaussian n n))) := by
    refine Integrable.of_bound h.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (accept_nonneg _ _)]
    exact accept_le_one _ _
  have e : priorSamples prior T
      = Measure.map smap (prior.prod (Measure.pi (fun _ : Fin T => fullGaussian n n))) := rfl
  rw [e, integral_map measurable_smap.aemeasurable (measurable_accept test).aestronglyMeasurable,
    integral_prod _ hi]
  rfl

lemma frobenius_outer (u : Fin n → ℝ) (hu : dot u u = 1) : frobenius (outer u) = 1 := by
  unfold frobenius
  rw [Real.sqrt_eq_one]
  have : ∑ i, ∑ j, outer u i j ^ 2 = dot u u ^ 2 := by
    unfold outer dot
    rw [sq (∑ i, u i * u i), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [this, hu, one_pow]

lemma psd_outer (u : Fin n → ℝ) : (outer u).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star u
  rwa [star_trivial] at h

lemma rank_outer (u : Fin n → ℝ) : (outer u).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le u u

lemma measurable_yes : Measurable (fun g : Fin n → ℝ => outer (unitDirection g)) := by
  refine measurable_matrix _ fun i j => ?_
  show Measurable (fun g : Fin n → ℝ => unitDirection g i * unitDirection g j)
  exact ((measurable_pi_apply i).comp measurable_unitDirection).mul
    ((measurable_pi_apply j).comp measurable_unitDirection)

lemma measurable_no : Measurable (noTarget (n := n)) := by
  refine measurable_matrix _ fun i j => ?_
  have a : ∀ k, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => unitDirection p.1 k) :=
    fun k => (measurable_pi_apply k).comp (measurable_unitDirection.comp measurable_fst)
  have b : ∀ k, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => secondDirection p.1 p.2 k) :=
    fun k => (measurable_pi_apply k).comp measurable_secondDirection
  show Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => (Real.sqrt 2)⁻¹ *
    (unitDirection p.1 i * unitDirection p.1 j +
      secondDirection p.1 p.2 i * secondDirection p.1 p.2 j))
  exact (((a i).mul (a j)).add ((b i).mul (b j))).const_mul _

lemma yes_prob (n : ℕ) : IsProbabilityMeasure (yesPrior n) := by
  unfold yesPrior
  rw [coordinateLaw_eq]
  exact Measure.isProbabilityMeasure_map measurable_yes.aemeasurable

lemma no_prob (n : ℕ) : IsProbabilityMeasure (noPrior n) := by
  unfold noPrior
  rw [coordinateLaw_eq]
  exact Measure.isProbabilityMeasure_map measurable_no.aemeasurable

lemma yes_bound (hn : 2 ≤ n) (test : StatisticalTest (Observation n n) T)
    (hG : RankGuarantee test (fullObservationLaw 0) 1 (Real.sqrt (2 - Real.sqrt 2))
      ((9 : ℝ) / 10) (fun A => A.PosSemidef)) :
    (9:ℝ) / 10 ≤ ∫ A, G test A ∂yesPrior n := by
  have e : yesPrior n = Measure.map (fun g => outer (unitDirection g)) (gam n) := rfl
  rw [e, integral_map measurable_yes.aemeasurable (measurable_G test).aestronglyMeasurable]
  have hi : Integrable (fun g => G test (outer (unitDirection g))) (gam n) := by
    refine Integrable.of_bound ((measurable_G test).comp measurable_yes).aestronglyMeasurable 1
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (G_bounds _ _).1]
    exact (G_bounds _ _).2
  have h : ∀ᵐ g ∂gam n, (9:ℝ) / 10 ≤ G test (outer (unitDirection g)) := by
    filter_upwards [ae_ne_zero (n := n) (by omega)] with g hg
    rw [← acceptance_eq]
    exact (hG _ (frobenius_outer _ (dot_self_unit g hg)) (psd_outer _)).1 (rank_outer _)
  have := integral_mono_ae (integrable_const ((9:ℝ)/10)) hi h
  simpa using this

lemma no_bound (hn : 2 ≤ n) (test : StatisticalTest (Observation n n) T)
    (hG : RankGuarantee test (fullObservationLaw 0) 1 (Real.sqrt (2 - Real.sqrt 2))
      ((9 : ℝ) / 10) (fun A => A.PosSemidef)) :
    ∫ A, G test A ∂noPrior n ≤ (1:ℝ) / 10 := by
  have := no_prob n
  have hi : Integrable (G test) (noPrior n) := by
    refine Integrable.of_bound (measurable_G test).aestronglyMeasurable 1
      (ae_of_all _ fun g => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (G_bounds _ _).1]
    exact (G_bounds _ _).2
  have hsupp : ∀ᵐ A ∂noPrior n, A ∈ (noPrior n).support := Measure.support_mem_ae
  have e : noPrior n = Measure.map noTarget ((gam n).prod (gam n)) := rfl
  have hpsd : ∀ p : (Fin n → ℝ) × (Fin n → ℝ), (noTarget p).PosSemidef := by
    intro p
    exact ((psd_outer _).add (psd_outer _)).smul (inv_nonneg.mpr (Real.sqrt_nonneg 2))
  have h1 : ∀ᵐ p ∂(gam n).prod (gam n), noTarget p ∈ (noPrior n).support := by
    refine ae_of_ae_map measurable_no.aemeasurable ?_
    rw [← e]; exact hsupp
  have h : ∀ᵐ p ∂(gam n).prod (gam n), G test (noTarget p) ≤ (1:ℝ) / 10 := by
    filter_upwards [h1] with p hp
    obtain ⟨hf, -, hd⟩ := MatrixSenseRank.Testing.Supplement.lemma_7 n hn _ hp
    have hdist : Real.sqrt (2 - Real.sqrt 2) ≤ rankDistance 1 (noTarget p) := by
      unfold rankDistance
      refine le_csInf (Set.Nonempty.image _ ?_) ?_
      · have i0 : Fin n := ⟨0, by omega⟩
        set w : Fin n → ℝ := Pi.single i0 1 with hw
        have hww : dot w w = 1 := by
          unfold dot
          rw [Finset.sum_eq_single i0]
          · simp [hw]
          · intro j _ hj; simp [hw, hj]
          · simp
        exact ⟨outer w, rank_outer w, frobenius_outer w hww⟩
      · rintro x ⟨B, ⟨hBr, hBf⟩, rfl⟩
        refine hd B ?_ hBf
        have hle : B.rank ≤ 1 := hBr
        have hne : B.rank ≠ 0 := by
          intro h0
          have hB0 : B = 0 := by
            have h2 : LinearMap.range B.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h0
            rw [LinearMap.range_eq_bot] at h2
            refine Matrix.ext_of_mulVec_single fun j => ?_
            have := LinearMap.congr_fun h2 (Pi.single j 1)
            rw [Matrix.mulVecLin_apply] at this
            rw [this, Matrix.zero_mulVec]
            rfl
          rw [hB0] at hBf
          simp [frobenius] at hBf
        omega
    rw [← acceptance_eq]
    have := (hG _ hf (hpsd p)).2 hdist
    linarith
  rw [e, integral_map measurable_no.aemeasurable (measurable_G test).aestronglyMeasurable]
  rw [e] at hi
  have hi' := (integrable_map_measure (measurable_G test).aestronglyMeasurable
    measurable_no.aemeasurable).mp hi
  have := integral_mono_ae hi' (integrable_const ((1:ℝ)/10)) h
  simpa using this

end MatrixSenseRank.Testing.Supplement.Dev.T1

namespace MatrixSenseRank.Testing.Supplement

theorem chk_theorem_1 :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ n T : ℕ, n₀ ≤ n →
        ∀ test : StatisticalTest (Observation n n) T,
          RankGuarantee test (fullObservationLaw 0) 1
            (Real.sqrt (2 - Real.sqrt 2)) ((9 : ℝ) / 10)
            (fun A => A.PosSemidef) → c * n ≤ T := by
  obtain ⟨c1, C1, hc1, hC1, h8⟩ := MatrixSenseRank.Testing.Supplement.lemma_8
  obtain ⟨c2, C2, hc2, hC2, h9⟩ := MatrixSenseRank.Testing.Supplement.lemma_9
  set s : ℝ := Real.sqrt C1 + Real.sqrt C2 with hs
  have hs0 : 0 < s := add_pos (Real.sqrt_pos.mpr hC1) (Real.sqrt_pos.mpr hC2)
  set c : ℝ := min (min c1 c2) ((4 / 5 / s) ^ 2) with hc
  have hc0 : 0 < c := lt_min (lt_min hc1 hc2) (pow_pos (div_pos (by norm_num) hs0) 2)
  refine ⟨c, hc0, 2, le_rfl, fun n T hn test hG => ?_⟩
  by_contra hlt
  push Not at hlt
  have hn0 : (0:ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have := Dev.T1.yes_prob n
  have := Dev.T1.no_prob n
  have hy := Dev.T1.yes_bound hn test hG
  have hz := Dev.T1.no_bound hn test hG
  rw [← Dev.T1.integral_priorSamples test] at hy hz
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have e : ∀ μ : Measure (Fin 0 → Observation n n), IsProbabilityMeasure μ →
        ∫ s, test.accept s ∂μ = test.accept default := by
      intro μ _
      rw [integral_unique, probReal_univ, one_smul]
      exact congrArg test.accept (Subsingleton.elim _ _)
    rw [e _ inferInstance] at hy hz
    linarith
  have hcn1 : (T:ℝ) ≤ c1 * n :=
    hlt.le.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hn0.le)
  have hcn2 : (T:ℝ) ≤ c2 * n :=
    hlt.le.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hn0.le)
  have g1 := Dev.T1.chi_gap (priorSamples (yesPrior n) T) (nullSamples n T) (C1 * T / n)
    (by positivity) (h8 n T hn hT hcn1) test.accept (Dev.T1.measurable_accept test)
    (Dev.T1.accept_nonneg test) (Dev.T1.accept_le_one test)
  have g2 := Dev.T1.chi_gap (priorSamples (noPrior n) T) (nullSamples n T) (C2 * T / n)
    (by positivity) (h9 n T hn hT hcn2) test.accept (Dev.T1.measurable_accept test)
    (Dev.T1.accept_nonneg test) (Dev.T1.accept_le_one test)
  have e1 : Real.sqrt (C1 * T / n) = Real.sqrt C1 * Real.sqrt (T / n) := by
    rw [mul_div_assoc, Real.sqrt_mul hC1.le]
  have e2 : Real.sqrt (C2 * T / n) = Real.sqrt C2 * Real.sqrt (T / n) := by
    rw [mul_div_assoc, Real.sqrt_mul hC2.le]
  have h45 : (4:ℝ) / 5 ≤ s * Real.sqrt (T / n) := by
    have a := (abs_le.mp g1).2
    have b := (abs_le.mp g2).1
    rw [e1] at a
    rw [e2] at b
    rw [hs, add_mul]
    linarith
  have hr : (T:ℝ) / n < (4 / 5 / s) ^ 2 := by
    have : (T:ℝ) / n < c := by rw [div_lt_iff₀ hn0]; exact hlt
    exact this.trans_le (min_le_right _ _)
  have hr2 : Real.sqrt (T / n) < 4 / 5 / s :=
    (Real.sqrt_lt' (div_pos (by norm_num) hs0)).mpr hr
  have : s * Real.sqrt (T / n) < 4 / 5 := by
    have := mul_lt_mul_of_pos_left hr2 hs0
    rwa [mul_div_cancel₀ _ hs0.ne'] at this
  linarith

end MatrixSenseRank.Testing.Supplement

end

theorem solution : type_of% @MatrixSenseRank.Testing.Supplement.chk_theorem_1 := @MatrixSenseRank.Testing.Supplement.chk_theorem_1
