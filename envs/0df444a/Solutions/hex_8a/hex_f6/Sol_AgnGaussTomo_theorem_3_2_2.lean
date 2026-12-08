-- Prove2me | solution 2 for AgnGaussTomo.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:33:30.30542+00:00
-- url     : https://prove2.me/submissions/ad3e2ead-a147-42ca-a192-41de49b7e12b

import Mathlib
import Theorems.hex_fd.hex_53.Thm_AgnGaussTomo_robust_gaussian_parameter_estimation
import Theorems.hex_08.hex_d1.Thm_AgnGaussTomo_heterodyne_reconstruction
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Definitions.hex_4a.hex_70.Def_AgnGaussTomo_energy
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_5c.hex_fe.Def_AgnGaussTomo_frobNorm
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
import Theorems.hex_1d.hex_b3.Thm_BosonicResources_lemma_A3
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_b7.hex_97.Thm_AgnGaussTomo_gaussian_seed_measurement_exists
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_93.hex_a5.Thm_BosonicLearn_gaussianState_classical_family
import Theorems.hex_fa.hex_31.Thm_LogLogJam_Supplement_nonadaptive_transcript_product

open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open Matrix MeasureTheory ProbabilityTheory MarkovChainCLT BosonicLearn
open scoped ENNReal Matrix MatrixOrder InnerProductSpace

namespace AgnGaussTomo
namespace RobustHeterodyne
noncomputable section

private lemma vacuum_device (n : ℕ) :
    ∃ P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)),
      BosonicResources.IsGaussianMeasurement P ((1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) := by
  let W := (1/2:ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  obtain ⟨s,hs,hpure⟩ := BosonicResources.pure_covariance_realization W (PosDef.one.smul (by norm_num)) (by
    dsimp only
    simp [W, smul_smul] <;> norm_num)
  exact gaussian_seed_measurement_exists s W hs hpure

private lemma quadratic_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    (z ∘ e) ⬝ᵥ ((S.submatrix e e) *ᵥ (z ∘ e)) = z ⬝ᵥ (S *ᵥ z) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by ext i; simp
  rw [he, comp_equiv_dotProduct_comp_equiv]

private lemma gaussian_coordinate_change {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    (multivariateGaussian μ S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian (WithLp.toLp 2 (μ.ofLp ∘ e.symm)) (S.submatrix e.symm e.symm) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoord (x : EuclideanSpace ℝ ι) : (L x).ofLp = x.ofLp ∘ e.symm := rfl
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨v, rfl⟩ := L.surjective t
  have hmap : charFun ((multivariateGaussian μ S).map L) (L v) = charFun (multivariateGaussian μ S) v := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [L.inner_map_map]
  rw [hmap, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian (hS.posSemidef.submatrix e.symm)]
  change Complex.exp (↑(inner ℝ v μ) * Complex.I - ↑(v.ofLp ⬝ᵥ S *ᵥ v.ofLp)/ 2) =
    Complex.exp (↑(inner ℝ (L v) (L μ)) * Complex.I -
       ↑((L v).ofLp ⬝ᵥ S.submatrix e.symm e.symm *ᵥ (L v).ofLp)/2)
  rw [L.inner_map_map, hcoord, quadratic_reindex]

private lemma tv_map_contraction {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  unfold tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    refine le_csSup ?_ ⟨f ⁻¹' s,hf hs,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    change |μ.real A - ν.real A| ≤ 1
    rw [abs_le]
    have hμ : μ.real A ≤ 1 := measureReal_le_one
    have hν : ν.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),measureReal_nonneg (μ := ν) (s := A)]

/-- Lemma A.3 on arbitrary finite coordinate types. Coordinates can be grouped or interleaved
without affecting the bound. -/
private lemma gaussian_geometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 u) A)
      (multivariateGaussian (WithLp.toLp 2 v) B) ≤ t) (ht' : t ≤ 1/600) :
    Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤ 200*t ∧
    Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))) ≤ 200*t := by
  let e := Fintype.equivFin ι
  let P := multivariateGaussian (WithLp.toLp 2 u) A
  let Q := multivariateGaussian (WithLp.toLp 2 v) B
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have ht2 := tv_map_contraction L L.continuous.measurable P Q
  change tvDist ((multivariateGaussian (WithLp.toLp 2 u) A).map L)
     ((multivariateGaussian (WithLp.toLp 2 v) B).map L) ≤ tvDist P Q at ht2
  rw [gaussian_coordinate_change e _ _ hA, gaussian_coordinate_change e _ _ hB] at ht2
  have h := (BosonicResources.lemma_A3 _ _ _ _ (hA.submatrix e.symm.injective)
      (hB.submatrix e.symm.injective) ((ht2.trans ht).trans ht')).1.trans (ht2.trans ht)
  have hi : ((B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm) *
      (B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm)).trace =
      (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace := by
    have hsub : A.submatrix e.symm e.symm - B.submatrix e.symm e.symm =
        (A-B).submatrix e.symm e.symm := rfl
    simp only [Matrix.inv_submatrix_equiv, hsub, Matrix.submatrix_mul_equiv,
      Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i => (B⁻¹ * (A-B) * B⁻¹ * (A-B)) i i)
  have hz : ((v ∘ e.symm) - (u ∘ e.symm)) = (v-u) ∘ e.symm := rfl
  rw [hi, hz, Matrix.inv_submatrix_equiv, quadratic_reindex] at h
  constructor <;> linarith [le_max_left (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u)))), le_max_right (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))))]

private lemma traceDist_zero_modes (ρ σ : State (Occupation (Fin 0))) :
    traceDist σ.coefficients ρ.coefficients = 0 := by
  have huniq : ∀ u v : Occupation (Fin 0), u = v := fun u v => funext fun i => i.elim0
  have hval : ∀ (τ : State (Occupation (Fin 0))) (u v : Occupation (Fin 0)),
      τ.coefficients u v = 1 := by
    intro τ u v
    have hd := τ.density
    rw [huniq v u]
    have him : (τ.coefficients u u).im = 0 := by
      classical
      have h := (hd.2.1 {u} (fun _ => 1)).1
      simpa using h
    have hre : (τ.coefficients u u).re = 1 := by
      have h := hd.2.2.2
      rw [tsum_eq_single u (fun i hi => absurd (huniq i u) hi)] at h
      exact h
    exact Complex.ext (by simp [hre]) (by simp [him])
  have heq : σ.coefficients - ρ.coefficients = 0 := by
    ext u v
    simp [hval σ u v, hval ρ u v]
  unfold traceDist
  rw [heq]
  have h0 : traceSize (0 : Matrix (Occupation (Fin 0)) (Occupation (Fin 0)) ℂ) = 0 := by
    refine le_antisymm ?_ (by simp)
    let e : NuclearExpansion (0 : Matrix (Occupation (Fin 0)) (Occupation (Fin 0)) ℂ) :=
      { left := fun _ => 0
        right := fun _ => 0
        summable := by simp [summable_zero]
        coefficients := by
          intro i j
          simp }
    have h : traceSize (0 : Matrix (Occupation (Fin 0)) (Occupation (Fin 0)) ℂ) ≤
        ENNReal.ofReal (∑' n : ℕ, ‖e.left n‖ * ‖e.right n‖) := iInf_le _ e
    simpa [e] using h
  rw [h0]
  simp

private def iidScheme {n N : ℕ} {O : Type} [MeasurableSpace O] [Inhabited O]
    (P : FockPOVM (Occupation (Fin n)) O) : AdaptiveScheme n N O := by
  classical
  refine {
    povm := fun _ _ => P
    round := fun X _ => Kernel.const _ (if IsDensity X then P.law X else Measure.dirac default)
    round_markov := ?_
    round_born := ?_ }
  · intro X t
    split_ifs with h
    · have := P.law_prob X h
      infer_instance
    · infer_instance
  · intro X hX t x
    simp [hX]

private lemma iid_transcript {n N : ℕ} {O : Type} [MeasurableSpace O] [Inhabited O]
    (P : FockPOVM (Occupation (Fin n)) O) (ρ : State (Occupation (Fin n))) :
    transcriptLaw (iidScheme P : AdaptiveScheme n N O) ρ.coefficients =
      Measure.pi (fun _ : Fin N => P.law ρ.coefficients) :=
  LogLogJam.Supplement.nonadaptive_transcript_product _ ρ (fun _ _ _ => rfl)

private def groupEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ InterleavedQuadrature (Fin n) where
  toFun := groupIdx
  invFun i := if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨j,k⟩; fin_cases k <;> rfl

private lemma grouped_gaussian {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hp : GaussianAt π.coefficients m V) :
    IsGaussianState π (m ∘ groupIdx) ((1 / 2 : ℝ) • grouped V) := by
  let e := groupEquiv n
  change GaussianAt π.coefficients (fun i => m (e (e.symm i)))
    (fun i j => 2 * ((1/2 : ℝ) * V (e (e.symm i)) (e (e.symm j))))
  simpa only [Equiv.apply_symm_apply, ← mul_assoc, one_div, mul_inv_cancel₀ (two_ne_zero' ℝ),
    one_mul] using hp

/-- The matrix trace and quadratic form in the published local Gaussian TV bound
are the squared whitened Frobenius and Mahalanobis errors. -/
private lemma moments_of_tv {ι : Type} [Fintype ι] [DecidableEq ι]
    (a m : ι → ℝ) (U C : Matrix ι ι ℝ) (hU : U.PosDef) (hC : C.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 a) U)
       (multivariateGaussian (WithLp.toLp 2 m) C) ≤ t) (ht' : t ≤ 1 / 600) :
    GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ (a-m)) ≤ 200*t ∧
      frobNorm (GaussEITomo.invSqrt C * U * GaussEITomo.invSqrt C - 1) ≤ 200*t := by
  obtain ⟨hcov,hmean⟩ := gaussian_geometry a m U C hU hC t ht ht'
  let R := CFC.sqrt C
  let T := R⁻¹
  have hR : R * R = C := CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg
  have hunit : IsUnit R := by
    apply (isUnit_pow_iff (show 2 ≠ 0 by decide)).mp
    rw [sq,hR]
    exact hC.isUnit
  have hdet := R.isUnit_iff_isUnit_det.mp hunit
  have hT : Tᵀ = T := (CFC.sqrt_nonneg C).posSemidef.inv.isHermitian.eq
  have hTT : T*T = C⁻¹ := by rw [← hR, Matrix.mul_inv_rev]
  have hrtr : T*C*T = 1 := by
    rw [← hR, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul, Matrix.mul_nonsing_inv _ hdet]
  have hn : (m-a) = -(a-m) := by abel
  constructor
  · convert hmean using 1
    unfold GaussEITomo.vnorm2
    congr 1
    change ∑ i, (T *ᵥ (a - m)) i ^ 2 = _
    rw [hn, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, ← hTT, ← mulVec_mulVec,
      dotProduct_mulVec, ← hT, vecMul_transpose, hT]
    simp [dotProduct, sq]
  · let D := U-C
    let X := T*D*T
    have hX : Xᵀ = X := by
      simp only [X,D,transpose_mul,transpose_sub,hT,show Uᵀ = U from hU.isHermitian.eq,
        show Cᵀ = C from hC.isHermitian.eq,Matrix.mul_assoc]
    have hdiff : T*U*T - 1 = X := by dsimp [X,D]; rw [mul_sub,sub_mul,hrtr]
    have hsq : (X*X).trace = (C⁻¹ * D * C⁻¹ * D).trace := by
      calc (X*X).trace = (T * (D*T*T*D) * T).trace := by dsimp [X]; noncomm_ring
           _ = (T*T*(D*T*T*D)).trace := trace_mul_cycle _ _ _
           _ = (C⁻¹ * D * C⁻¹ * D).trace := by rw [hTT]; congr 1; rw [← hTT]; noncomm_ring
    change frobNorm (T*U*T-1) ≤ 200*t
    rw [hdiff]
    convert hcov using 1
    unfold frobNorm
    congr 1
    rw [← hsq]
    simp only [Matrix.trace, diag, Matrix.mul_apply, Real.norm_eq_abs, sq_abs]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij := congrFun (congrFun hX i) j
    change X j i = X i j at hij
    rw [hij, sq]

private lemma relative_moments_in_coordinates {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Fin d ≃ ι) (a : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (m : ι → ℝ) (C : Matrix ι ι ℝ) (hU : U.PosDef) (hC : C.PosDef)
    (t : ℝ) (ht' : t ≤ 1 / 600)
    (ht : tvDist (multivariateGaussian a U)
      (multivariateGaussian (WithLp.toLp 2 (m ∘ b)) (C.submatrix b b)) ≤ t) :
    let ah := a.ofLp ∘ b.symm
    let Uh := U.submatrix b.symm b.symm
    Uh.transpose = Uh ∧
      GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ (ah - m)) ≤ 200*t ∧
      frobNorm (GaussEITomo.invSqrt C * Uh * GaussEITomo.invSqrt C - 1) ≤ 200*t := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ b
  have h := (tv_map_contraction L L.continuous.measurable _ _).trans ht
  rw [gaussian_coordinate_change b a U hU,
    gaussian_coordinate_change b _ _ (hC.submatrix b.injective)] at h
  have mback : ((m ∘ b) ∘ b.symm) = m := by funext i; simp
  have cback : (C.submatrix b b).submatrix b.symm b.symm = C := by ext i j; simp
  simp only [mback, cback] at h
  have hu := hU.submatrix b.symm.injective
  exact ⟨hu.isHermitian.eq, moments_of_tv _ _ _ _ hu hC t h ht'⟩

private lemma lift_classical_estimator {n N : ℕ} (δ o : ℝ) (ho : 0 ≤ o) (hsmall : 7*o ≤ 1/600)
    (a : (Fin N → EuclideanSpace ℝ (Fin (n+n))) → EuclideanSpace ℝ (Fin (n+n)))
    (U : (Fin N → EuclideanSpace ℝ (Fin (n+n))) → Matrix (Fin (n+n)) (Fin (n+n)) ℝ)
    (hU : ∀ x, (U x).PosDef)
    (hstat : ∀ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n+n))),
        ∃ G : Set (Fin N → EuclideanSpace ℝ (Fin (n+n))), MeasurableSet G ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin N => (P : Measure _)) G ∧
          ∀ x ∈ G, ∀ (μ : EuclideanSpace ℝ (Fin (n+n))) (B : Matrix (Fin (n+n)) (Fin (n+n)) ℝ),
            B.PosDef → tvDist (P : Measure _) (multivariateGaussian μ B) ≤ o →
            tvDist (multivariateGaussian (a x) (U x)) (multivariateGaussian μ B) ≤ 7*o) :
    ∃ (S : AdaptiveScheme n N (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
      (ahat : (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → (InterleavedQuadrature (Fin n) → ℝ))
      (Uhat : (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → OscillatorCovariance (Fin n)),
      ∀ (ρ π : State (Occupation (Fin n))) m V, GaussianAt π.coefficients m V →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o →
        Succeeds S ρ.coefficients (fun x =>
          let C := (1/2 : ℝ) • (V+1)
          (Uhat x).transpose = Uhat x ∧
          GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ (ahat x - m)) ≤ 1400*o ∧
          frobNorm (GaussEITomo.invSqrt C * Uhat x * GaussEITomo.invSqrt C - 1) ≤ 1400*o) δ := by
  classical
  obtain ⟨P,hP⟩ := vacuum_device n
  let e : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
  let b := e.symm.trans (groupEquiv n)
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let f (x : Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := fun i => L (x i)
  have hf : Measurable f := measurable_pi_lambda _ fun i =>
    L.continuous.measurable.comp (measurable_pi_apply i)
  refine ⟨iidScheme P, fun x => (a (f x)).ofLp ∘ b.symm,
    fun x => (U (f x)).submatrix b.symm b.symm, ?_⟩
  intro ρ π m V hπ hclose
  let law := P.law ρ.coefficients
  let _ : IsProbabilityMeasure law := P.law_prob _ ρ.density
  let _ : IsProbabilityMeasure (P.law π.coefficients) := P.law_prob _ π.density
  let _ : IsProbabilityMeasure (law.map L) := Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  let sample : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n+n))) := ⟨law.map L, inferInstance⟩
  obtain ⟨G,hG,hmass,hgood⟩ := hstat sample
  let C := (1/2 : ℝ) • (V+1)
  let Z := (1/2 : ℝ) • grouped V
  have hg : IsGaussianState π (m ∘ groupIdx) Z := grouped_gaussian π m V hπ
  have hZ := (BosonicResources.gaussian_overlap π π _ _ _ _ hg hg).1
  let B := Z + (1/2 : ℝ) • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
  have hB : B.PosDef := hZ.add (Matrix.PosDef.one.smul (by norm_num : (0:ℝ)<1/2))
  have coordB : B = C.submatrix (groupEquiv n) (groupEquiv n) := by
    change (1/2 : ℝ) • (V.submatrix (groupEquiv n) (groupEquiv n)) + (1/2 : ℝ) • 1 = _
    rw [show C.submatrix (groupEquiv n) (groupEquiv n) =
        (1/2 : ℝ) • ((V.submatrix (groupEquiv n) (groupEquiv n)) +
          (1 : OscillatorCovariance (Fin n)).submatrix (groupEquiv n) (groupEquiv n)) from rfl,
          submatrix_one_equiv, smul_add]
  have hC : C.PosDef := by
    have h := hB.submatrix (groupEquiv n).symm.injective
    rw [coordB] at h
    simpa using h
  have coordinateLaw : (P.law π.coefficients).map L =
      multivariateGaussian (WithLp.toLp 2 (m ∘ b)) (C.submatrix b b) := by
    rw [BosonicResources.gaussian_measurement_law P _ hP π _ Z hg,
      gaussian_coordinate_change e _ _ hB]
    have hi : B.submatrix e.symm e.symm = C.submatrix b b := by rw [coordB]; rfl
    exact congrArg (multivariateGaussian (WithLp.toLp 2 (m ∘ b))) hi
  have htv : tvDist (sample : Measure _) (multivariateGaussian (WithLp.toLp 2 (m ∘ b))
      (C.submatrix b b)) ≤ o := by
    rw [← coordinateLaw]
    apply (tv_map_contraction L L.continuous.measurable law (P.law π.coefficients)).trans
    exact (ENNReal.ofReal_le_ofReal_iff ho).mp ((fockPOVM_tv_le_traceDist P ρ π).trans hclose)
  refine ⟨f ⁻¹' G, hf hG, ?_, ?_⟩
  · intro x hx
    have h := hgood (f x) hx _ _ (hC.submatrix b.injective) htv
    have he := relative_moments_in_coordinates b _ _ m C (hU (f x)) hC _ hsmall h
    simpa only [← mul_assoc, show (200:ℝ)*7=1400 by norm_num] using he
  · rw [iid_transcript, ← Measure.map_apply hf hG]
    change ENNReal.ofReal (1-δ) ≤ ((Measure.pi fun _ : Fin N => law).map f) G
    rw [Measure.pi_map_pi (f := fun _ : Fin N => L) (fun _ => L.continuous.measurable.aemeasurable)]
    exact hmass

private lemma sample_budget {N n : ℕ} {o δ : ℝ} (ho : 0 < o) (hδ : 0 < δ) (hδ' : δ < 1/2)
    (hN : (N : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
      Real.log (Real.exp 1 + (n+n : ℕ) + 1/δ + 1/o) / o^2) :
    (N : ℝ) ≤ 10000000 * (n : ℝ)^2 * Real.log (1/δ)^5 / o^2 *
      Real.log (Real.exp 1 + n + 1/δ + 1/o) ^ (10000000 : ℝ) := by
  let A : ℝ := Real.exp 1 + n + 1/δ + 1/o
  have hA : Real.exp 1 ≤ A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) n, one_div_pos.mpr hδ, one_div_pos.mpr ho]
  have hApos : 0 < A := (Real.exp_pos _).trans_le hA
  have hL : 1 ≤ Real.log A := by simpa using Real.log_le_log (Real.exp_pos 1) hA
  have hnA : (n:ℝ) ≤ A := by dsimp [A]; linarith [Real.exp_pos (1:ℝ), one_div_pos.mpr hδ, one_div_pos.mpr ho]
  have hbig : Real.log (Real.exp 1 + (n+n : ℕ) + 1/δ + 1/o) ≤ 2*Real.log A := by
    have he : Real.exp 1 + (n+n : ℕ) + 1/δ + 1/o ≤ 2*A := by push_cast; dsimp [A] at *; linarith
    have hh := Real.log_le_log (by positivity) he
    rw [Real.log_mul (by norm_num) hApos.ne'] at hh
    linarith [Real.log_two_lt_d9]
  have hlogδ : 1/2 ≤ Real.log (1/δ) := by
    have h2 : (2:ℝ) ≤ 1/δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h2, Real.log_two_gt_d9]
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hlogδ 5
  have hc : (262144:ℝ) ≤ 10000000 * Real.log (1/δ)^5 := by norm_num only [one_div, inv_pow, Nat.reducePow] at hp ⊢; linarith
  have hpow : Real.log A ≤ Real.log A ^ (10000000:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1:ℝ) ≤ 10000000)
  apply hN.trans
  calc
    _ ≤ 32768 * ((n+n : ℕ) : ℝ)^2 * (2*Real.log A) / o^2 := by gcongr
    _ = (262144 * (n:ℝ)^2 / o^2) * Real.log A := by push_cast; ring
    _ ≤ ((10000000 * Real.log (1/δ)^5) * (n:ℝ)^2 / o^2) * Real.log A ^ (10000000:ℝ) := by gcongr
    _ = _ := by ring

private lemma enlarge_error (w o : ℝ) (ho : 0 ≤ o) :
    ENNReal.ofReal (100*w*(1400*o)) ≤
      ENNReal.ofReal (10000000*w*(o*(1+|Real.log o|) ^ (10000000:ℝ))) := by
  by_cases hw : 0 ≤ w
  · apply ENNReal.ofReal_le_ofReal
    have h : (1:ℝ) ≤ (1+|Real.log o|)^(10000000:ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg (Real.log o)]) (by norm_num)
    calc
      _ = (140000 * w) * o := by ring
      _ ≤ (10000000*w) * o := by gcongr; norm_num
      _ ≤ _ := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) h
  · rw [ENNReal.ofReal_of_nonpos (by nlinarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hw) ho])]
    exact bot_le

end
end RobustHeterodyne
end AgnGaussTomo
open AgnGaussTomo RobustHeterodyne

theorem solution : ∃ optBarTr : ℝ, 0 < optBarTr ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (δ o : ℝ), 0 < δ → δ < 1 / 2 → 0 < o → o ≤ optBarTr →
      ∃ (N : ℕ) (O : Type) (_ : MeasurableSpace O) (S : BosonicLearn.AdaptiveScheme n N O)
        (est : (Fin N → O) → State (Occupation (Fin n))),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 * Real.log (1 / δ) ^ 5 / o ^ 2 *
          Real.log (Real.exp 1 + n + 1 / δ + 1 / o) ^ C ∧
        (∀ x, est x ∈ OptGaussTomo.boseGauss n) ∧
        ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
          (V : OscillatorCovariance (Fin n)),
          GaussianAt π.coefficients m V →
          BosonicLearn.traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o →
          Succeeds S ρ.coefficients (fun x =>
            BosonicLearn.traceDist ρ.coefficients (est x).coefficients ≤
                ENNReal.ofReal (C * ((n : ℝ) + V⁻¹.trace) * (o * (1 + |Real.log o|) ^ C)) ∧
            BosonicLearn.traceDist ρ.coefficients (est x).coefficients ≤
                ENNReal.ofReal (C * energy m V * (o * (1 + |Real.log o|) ^ C))) δ := by
  classical
  refine ⟨1/10000, by norm_num, 10000000, by norm_num, ?_⟩
  intro n δ o hδ hδ' ho hsmall
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨P,_⟩ := vacuum_device 0
    obtain ⟨g,_,hg,_⟩ := gaussianState_classical_family 0
    let s := g (0,0)
    obtain ⟨m,V,hs⟩ := hg (0,0)
    refine ⟨0, _, _, iidScheme P, fun _ => s, by simp, ?_, ?_⟩
    · intro x; exact ⟨_, _, hs⟩
    · intro ρ π μ C hπ hdist
      refine ⟨Set.univ, MeasurableSet.univ, ?_, ?_⟩
      · intro x _
        simp [traceDist_zero_modes s ρ]
      · rw [iid_transcript]
        let _ := P.law_prob ρ.coefficients ρ.density
        simpa using (ENNReal.ofReal_le_one.mpr (by linarith : 1-δ ≤ 1))
  · obtain ⟨N,a,U,hN,_,_,hU,hstat⟩ := robust_gaussian_parameter_estimation (n+n) (by omega)
      δ o hδ (by linarith) ho (by linarith)
    obtain ⟨S,mean,cov,hsuccess⟩ := lift_classical_estimator δ o ho.le (by linarith) a U hU hstat
    obtain ⟨decode,hd,htransfer⟩ := heterodyne_reconstruction n hn (1400*o) (by positivity) (by linarith)
    refine ⟨N, _, _, S, fun x => decode (mean x) (cov x), sample_budget ho hδ hδ' hN,
      fun x => hd _ _, ?_⟩
    intro ρ π m V hπ hclose
    obtain ⟨G,hG,hgood,hmass⟩ := hsuccess ρ π m V hπ hclose
    refine ⟨G,hG,?_,hmass⟩
    intro x hx
    obtain ⟨hs,hm,hv⟩ := hgood x hx
    have h := htransfer ρ π m V _ _ hπ (hclose.trans (ENNReal.ofReal_le_ofReal (by linarith))) hs hm hv
    exact ⟨h.1.trans (enlarge_error _ _ ho.le), h.2.trans (enlarge_error _ _ ho.le)⟩
