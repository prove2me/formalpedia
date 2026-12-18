-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_6_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:03:35.775411+00:00
-- url     : https://prove2.me/submissions/f63d0ba0-8f73-456d-a7b5-f2d27749ffbe

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter

section sec_Jensen2

open Matrix

namespace L62

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- quadratic form of a Hermitian functional calculus -/
lemma quad_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f : ℝ → ℝ) (ψ : n → ℂ) :
    star ψ ⬝ᵥ (cfc f H *ᵥ ψ) =
      ∑ k, ((f (hH.eigenvalues k) * ‖(star (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ) k‖ ^ 2 : ℝ) : ℂ) := by
  rw [hH.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ)
  set c : n → ℂ := star U *ᵥ ψ
  have h1 : (U * diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) * star U) *ᵥ ψ =
      U *ᵥ (diagonal (RCLike.ofReal ∘ f ∘ hH.eigenvalues) *ᵥ c) := by
    simp only [c, mulVec_mulVec, Matrix.mul_assoc]
  rw [h1, dotProduct_mulVec]
  have h2 : star ψ ᵥ* U = star c := by
    simp only [c, star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  rw [h2]
  simp only [dotProduct, mulVec_diagonal, Function.comp_apply, Pi.star_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  rw [← Complex.conj_mul']
  simp only [RCLike.star_def]
  change (starRingEnd ℂ) (c k) * (((f (hH.eigenvalues k) : ℝ) : ℂ) * c k) = _
  ring

/-- spectral Jensen inequality -/
lemma jensen_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (f g : ℝ → ℝ)
    (hg : ConvexOn ℝ Set.univ g) (hfg : ∀ y, g y ≤ f y) (ψ : n → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) :
    g (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ (star ψ ⬝ᵥ (cfc f H *ᵥ ψ)).re := by
  set w : n → ℝ := fun k => ‖(star (hH.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ) k‖ ^ 2
  have hw0 : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ => by positivity
  have hw1 : ∑ k, w k = 1 := by
    have h := quad_cfc hH (fun _ => 1) ψ
    rw [cfc_const_one ℝ H, one_mulVec, hψ] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, one_mul, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hH' : (star ψ ⬝ᵥ (H *ᵥ ψ)).re = ∑ k, w k • hH.eigenvalues k := by
    have h := quad_cfc hH id ψ
    rw [cfc_id ℝ H] at h
    rw [h]
    simp only [Complex.re_sum, Complex.ofReal_re, id, smul_eq_mul, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hF : (star ψ ⬝ᵥ (cfc f H *ᵥ ψ)).re = ∑ k, w k * f (hH.eigenvalues k) := by
    rw [quad_cfc hH f ψ]
    simp only [Complex.re_sum, Complex.ofReal_re, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hH', hF]
  calc g (∑ k, w k • hH.eigenvalues k) ≤ ∑ k, w k • g (hH.eigenvalues k) :=
        hg.map_sum_le hw0 hw1 (fun k _ => Set.mem_univ _)
    _ ≤ ∑ k, w k * f (hH.eigenvalues k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hfg _) (hw0 k (Finset.mem_univ _))

/-- the squared Chebyshev matrix as a functional calculus -/
lemma cheb_sq_eq_cfc {H : Matrix n n ℂ} (hH : H.IsHermitian) (B : ℝ) (m : ℕ) :
    (Polynomial.aeval (((B : ℂ))⁻¹ • H) (Polynomial.Chebyshev.T ℂ (m : ℤ))) ^ 2 =
      cfc (fun y => ((Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ * y)) ^ 2) H := by
  have hsa : IsSelfAdjoint H := hH
  rw [← Polynomial.Chebyshev.map_T (algebraMap ℝ ℂ), Polynomial.aeval_map_algebraMap]
  have hs : ((B : ℂ))⁻¹ • H = (B⁻¹ : ℝ) • H := by
    rw [← Complex.ofReal_inv, Complex.coe_smul]
  rw [hs, ← cfc_polynomial (Polynomial.Chebyshev.T ℝ (m : ℤ)) ((B⁻¹ : ℝ) • H) ((IsSelfAdjoint.all (B⁻¹ : ℝ)).smul hsa)]
  rw [← cfc_comp_smul (B⁻¹ : ℝ) (fun y => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval y) H]
  rw [← cfc_pow (fun y => (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (B⁻¹ • y)) 2 H]
  rfl

end L62
end sec_Jensen2

section sec_Sphere2

open MeasureTheory Metric
open scoped RealInnerProductSpace Pointwise

namespace L62


lemma vol_ball_pos (ι : Type*) [Fintype ι] : 0 < (volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1) :=
  measure_ball_pos _ _ one_pos

lemma toSphere_univ_ne_zero (ι : Type*) [Fintype ι] (hd : 1 ≤ Fintype.card ι) :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ ≠ 0 := by
  rw [Measure.toSphere_apply_univ]
  refine mul_ne_zero ?_ (vol_ball_pos ι).ne'
  simp [finrank_euclideanSpace]; omega

lemma toSphere_univ_ne_top (ι : Type*) [Fintype ι] :
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ ≠ ⊤ := measure_ne_top _ _

instance sphere_prob (ι : Type*) [Fintype ι] [Fact (1 ≤ Fintype.card ι)] :
    IsProbabilityMeasure (RenyiGapFreeGirth.sphereMeasure ι) := by
  constructor
  simp only [RenyiGapFreeGirth.sphereMeasure, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (toSphere_univ_ne_zero ι Fact.out) (toSphere_univ_ne_top ι)

/-- the key cone inequality -/
lemma cone_ineq {ι : Type*} [Fintype ι] (w y : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) (hy : dist y ((13 / 14 : ℝ) • w) < 1 / 14) :
    (255 / 256 : ℝ) * ‖y‖ ≤ ⟪y, w⟫ := by
  set e : EuclideanSpace ℝ ι := y - (13 / 14 : ℝ) • w
  have hye : y = (13 / 14 : ℝ) • w + e := by simp [e]
  have he : ‖e‖ < 1 / 14 := by rw [dist_eq_norm] at hy; exact hy
  set t : ℝ := ⟪e, w⟫
  have ht : |t| ≤ ‖e‖ := by
    have := abs_real_inner_le_norm e w
    rw [hw, mul_one] at this; exact this
  have hww : ⟪w, w⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hinner : ⟪y, w⟫ = 13 / 14 + t := by
    rw [hye, inner_add_left, real_inner_smul_left, hww, mul_one]
  have hnorm : ‖y‖ ^ 2 = (13 / 14 : ℝ) ^ 2 + 2 * (13 / 14 : ℝ) * t + ‖e‖ ^ 2 := by
    rw [hye, norm_add_sq_real, norm_smul, real_inner_smul_left, hw]
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num), real_inner_comm]
    ring
  have ht1 : -(1 / 14 : ℝ) < t := by have := (abs_le.mp ht).1; linarith
  have ht2 : t < 1 / 14 := by have := (abs_le.mp ht).2; linarith
  have hpos : 0 < 13 / 14 + t := by linarith
  have hE : ‖e‖ ^ 2 < (1 / 14) ^ 2 := by
    have := norm_nonneg e
    nlinarith
  have hte : t ^ 2 ≤ ‖e‖ ^ 2 := by
    have := sq_abs t ▸ (pow_le_pow_left₀ (abs_nonneg t) ht 2)
    simpa using this
  have hsq : ((255 / 256 : ℝ) * ‖y‖) ^ 2 ≤ (13 / 14 + t) ^ 2 := by
    rw [mul_pow, hnorm]
    have h1 : (13 / 14 - 1 / 14 : ℝ) ^ 2 ≤ (13 / 14 + t) ^ 2 := by
      have : 0 ≤ (t + 1 / 14) * (2 * (13 / 14) + t - 1 / 14) := by
        apply mul_nonneg <;> linarith
      nlinarith
    have key : (13 / 14 + t) ^ 2 - (255 / 256 : ℝ) ^ 2 * ((13 / 14 : ℝ) ^ 2 + 2 * (13 / 14) * t + ‖e‖ ^ 2) =
        (1 - (255 / 256 : ℝ) ^ 2) * (13 / 14 + t) ^ 2 - (255 / 256 : ℝ) ^ 2 * (‖e‖ ^ 2 - t ^ 2) := by
      ring
    have h2 : (1 - (255 / 256 : ℝ) ^ 2) * (13 / 14 - 1 / 14 : ℝ) ^ 2 - (255 / 256 : ℝ) ^ 2 * (1 / 14) ^ 2 > 0 := by
      norm_num
    nlinarith
  rw [hinner]
  exact (pow_le_pow_iff_left₀ (by positivity) hpos.le (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- the cap -/
def cap {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) : Set (sphere (0 : EuclideanSpace ℝ ι) 1) := {x | (255 / 256 : ℝ) ≤ ⟪(x : EuclideanSpace ℝ ι), w⟫}

lemma cap_measurable {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) : MeasurableSet (cap w) := by
  unfold cap
  exact measurableSet_le measurable_const
    ((continuous_subtype_val.inner continuous_const).measurable)

lemma ball_subset_cone {ι : Type*} [Fintype ι] (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) :
    ball ((13 / 14 : ℝ) • w) (1 / 14) ⊆ Set.Ioo (0 : ℝ) 1 • (Subtype.val '' cap w) := by
  intro y hy
  rw [mem_ball] at hy
  have hcw : ‖(13 / 14 : ℝ) • w‖ = 13 / 14 := by rw [norm_smul, hw]; norm_num
  have hy1 : ‖y‖ < 1 := by
    have h := dist_triangle y ((13 / 14 : ℝ) • w) 0
    rw [dist_zero_right, dist_zero_right, hcw] at h
    linarith
  have hy0 : 0 < ‖y‖ := by
    have h := dist_triangle ((13 / 14 : ℝ) • w) y 0
    rw [dist_zero_right, dist_zero_right, hcw, dist_comm] at h
    linarith
  have hcone := cone_ineq w y hw hy
  have hz : ‖y‖⁻¹ • y ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy0.ne']
  let z : sphere (0 : EuclideanSpace ℝ ι) 1 := ⟨‖y‖⁻¹ • y, hz⟩
  have hzc : z ∈ cap w := by
    show (255 / 256 : ℝ) ≤ ⟪‖y‖⁻¹ • y, w⟫
    rw [real_inner_smul_left, le_inv_mul_iff₀ hy0]
    linarith
  refine Set.mem_smul.mpr ⟨‖y‖, ⟨hy0, hy1⟩, ‖y‖⁻¹ • y, ⟨z, hzc, rfl⟩, ?_⟩
  rw [smul_smul, mul_inv_cancel₀ hy0.ne', one_smul]

lemma cap_measure {ι : Type*} [Fintype ι] (hd : 1 ≤ Fintype.card ι) (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) :
    ENNReal.ofReal ((1 / 14 : ℝ) ^ Fintype.card ι) ≤ RenyiGapFreeGirth.sphereMeasure ι (cap w) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card ι := finrank_euclideanSpace
  have hnt : Nontrivial (EuclideanSpace ℝ ι) := by
    have : 0 < Module.finrank ℝ (EuclideanSpace ℝ ι) := by rw [hdim]; omega
    exact Module.nontrivial_of_finrank_pos this
  simp only [RenyiGapFreeGirth.sphereMeasure, Measure.smul_apply, smul_eq_mul]
  rw [Measure.toSphere_apply' _ (cap_measurable w), Measure.toSphere_apply_univ]
  have hsub := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ ι))) (ball_subset_cone w hw)
  rw [Measure.addHaar_ball _ _ (by norm_num : (0 : ℝ) ≤ 1 / 14), hdim] at hsub
  set V := (volume : Measure (EuclideanSpace ℝ ι)) (ball 0 1)
  have hV0 : V ≠ 0 := (vol_ball_pos ι).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hd0 : ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ENNReal)) ≠ 0 := by rw [hdim]; simp; omega
  have hdt : ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ENNReal)) ≠ ⊤ := ENNReal.natCast_ne_top _
  calc ENNReal.ofReal ((1 / 14 : ℝ) ^ Fintype.card ι)
      = ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ENNReal) * V)⁻¹ *
          ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ENNReal) * (ENNReal.ofReal ((1 / 14 : ℝ) ^ Fintype.card ι) * V)) := by
        rw [show ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ENNReal)) * (ENNReal.ofReal ((1 / 14 : ℝ) ^ Fintype.card ι) * V) =
            ENNReal.ofReal ((1 / 14 : ℝ) ^ Fintype.card ι) * ((Module.finrank ℝ (EuclideanSpace ℝ ι) : ENNReal) * V) by ring]
        rw [← mul_assoc, mul_comm _ (ENNReal.ofReal _), mul_assoc,
          ENNReal.inv_mul_cancel (mul_ne_zero hd0 hV0) (ENNReal.mul_ne_top hdt hVt), mul_one]
    _ ≤ _ := by gcongr

end L62
end sec_Sphere2

section sec_Avg2

open MeasureTheory Metric Matrix

namespace L62

variable {η : Type*} [Fintype η] {ι : Type*} [Fintype ι]

lemma integrable_sphere [IsFiniteMeasure (RenyiGapFreeGirth.sphereMeasure η)]
    {E : Type*} [NormedAddCommGroup E]
    (f : sphere (0 : EuclideanSpace ℝ η) 1 → E) (hf : Continuous f) :
    Integrable f (RenyiGapFreeGirth.sphereMeasure η) :=
  hf.integrable_of_hasCompactSupport
    (IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport f) (Set.subset_univ _))

lemma quad_sphereAvg [IsFiniteMeasure (RenyiGapFreeGirth.sphereMeasure η)]
    (f : EuclideanSpace ℝ η → Matrix ι ι ℂ) (hf : Continuous f) (ψ : ι → ℂ) :
    star ψ ⬝ᵥ (RenyiGapFreeGirth.sphereAvg f *ᵥ ψ) =
      ∫ x, star ψ ⬝ᵥ (f (x : EuclideanSpace ℝ η) *ᵥ ψ) ∂(RenyiGapFreeGirth.sphereMeasure η) := by
  have hint : ∀ i j, Integrable (fun x : sphere (0 : EuclideanSpace ℝ η) 1 =>
      f (x : EuclideanSpace ℝ η) i j) (RenyiGapFreeGirth.sphereMeasure η) := by
    intro i j
    apply integrable_sphere
    exact ((continuous_apply j).comp ((continuous_apply i).comp hf)).comp continuous_subtype_val
  simp only [RenyiGapFreeGirth.sphereAvg, dotProduct, mulVec, Matrix.of_apply]
  have hrow : ∀ i, Integrable (fun x : sphere (0 : EuclideanSpace ℝ η) 1 =>
      ∑ j, f (x : EuclideanSpace ℝ η) i j * ψ j) (RenyiGapFreeGirth.sphereMeasure η) :=
    fun i => integrable_finsetSum _ fun j _ => (hint i j).mul_const _
  symm
  rw [integral_finsetSum _ fun i _ => (hrow i).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ fun j _ => (hint i j).mul_const _]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const]

lemma herm_sphereAvg (f : EuclideanSpace ℝ η → Matrix ι ι ℂ) (hf : ∀ x, (f x).IsHermitian) :
    (RenyiGapFreeGirth.sphereAvg f).IsHermitian := by
  ext i j
  simp only [RenyiGapFreeGirth.sphereAvg, conjTranspose_apply, Matrix.of_apply]
  rw [show star (∫ x, f (x : EuclideanSpace ℝ η) j i ∂(RenyiGapFreeGirth.sphereMeasure η)) =
      (starRingEnd ℂ) (∫ x, f (x : EuclideanSpace ℝ η) j i ∂(RenyiGapFreeGirth.sphereMeasure η)) from rfl]
  rw [← integral_conj]
  congr 1; funext x
  have := congrFun (congrFun (hf (x : EuclideanSpace ℝ η)) i) j
  rw [conjTranspose_apply] at this
  exact this

end L62
end sec_Avg2

section sec_Gram

open Matrix
open scoped ComplexOrder RealInnerProductSpace

namespace L62

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Jensen for powers of a positive semidefinite matrix -/
lemma jensen_pow {H : Matrix n n ℂ} (hH : H.PosSemidef) (m : ℕ) (ψ : n → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) :
    ((star ψ ⬝ᵥ (H *ᵥ ψ)).re) ^ m ≤ (star ψ ⬝ᵥ ((H ^ m) *ᵥ ψ)).re := by
  have hh := hH.isHermitian
  set w : n → ℝ := fun k => ‖(star (hh.eigenvectorUnitary : Matrix n n ℂ) *ᵥ ψ) k‖ ^ 2
  have hw0 : ∀ k ∈ Finset.univ, 0 ≤ w k := fun k _ => by positivity
  have hw1 : ∑ k, w k = 1 := by
    have h := quad_cfc hh (fun _ => 1) ψ
    rw [cfc_const_one ℝ H, one_mulVec, hψ] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, one_mul, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  have hH' : (star ψ ⬝ᵥ (H *ᵥ ψ)).re = ∑ k, w k • hh.eigenvalues k := by
    have h := quad_cfc hh id ψ
    rw [cfc_id ℝ H] at h
    rw [h]
    simp only [Complex.re_sum, Complex.ofReal_re, id, smul_eq_mul, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hF : (star ψ ⬝ᵥ ((H ^ m) *ᵥ ψ)).re = ∑ k, w k * (hh.eigenvalues k) ^ m := by
    have h := quad_cfc hh (fun x => x ^ m) ψ
    rw [cfc_pow_id H m] at h
    rw [h]
    simp only [Complex.re_sum, Complex.ofReal_re, w]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hH', hF]
  have hev : ∀ k ∈ Finset.univ, hh.eigenvalues k ∈ Set.Ici (0 : ℝ) :=
    fun k _ => hH.eigenvalues_nonneg k
  have := (convexOn_pow m).map_sum_le hw0 hw1 hev
  simpa [smul_eq_mul] using this

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- the Gram factor of `L_z ψ` -/
noncomputable def gramA (W : κ → Matrix n n ℝ) (ψ : n → ℂ) : Matrix n κ ℂ :=
  Matrix.of fun i s => (RenyiGapFreeGirth.toC (W s) *ᵥ ψ) i

lemma testL_mulVec (W : κ → Matrix n n ℝ) (ψ : n → ℂ) (z : κ → ℂ) :
    RenyiGapFreeGirth.testL W z *ᵥ ψ = gramA W ψ *ᵥ z := by
  rw [RenyiGapFreeGirth.testL, Matrix.sum_mulVec]
  funext i
  rw [Finset.sum_apply]
  simp only [gramA, mulVec, dotProduct, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

lemma quad_conjT_mul {p q : Type*} [Fintype p] [Fintype q] (M : Matrix p q ℂ) (v : q → ℂ) :
    star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) = star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, star_mulVec]

lemma quad_gram (W : κ → Matrix n n ℝ) (ψ : n → ℂ) (z : κ → ℂ) :
    star ψ ⬝ᵥ (((RenyiGapFreeGirth.testL W z)ᴴ * RenyiGapFreeGirth.testL W z) *ᵥ ψ) =
      star z ⬝ᵥ (((gramA W ψ)ᴴ * gramA W ψ) *ᵥ z) := by
  rw [quad_conjT_mul, quad_conjT_mul, testL_mulVec]

/-- top-eigenvalue bounds for a positive semidefinite matrix -/
lemma eig_bounds [Nonempty κ] (G : Matrix κ κ ℂ) (hG : G.PosSemidef) :
    ∃ (lam : ℝ) (u : κ → ℂ), 0 ≤ lam ∧ star u ⬝ᵥ u = 1 ∧
      (∀ z, (star z ⬝ᵥ (G *ᵥ z)).re ≤ lam * (star z ⬝ᵥ z).re) ∧
      (∀ z, lam * ‖star u ⬝ᵥ z‖ ^ 2 ≤ (star z ⬝ᵥ (G *ᵥ z)).re) := by
  have hh := hG.isHermitian
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ hh.eigenvalues Finset.univ_nonempty
  set U : Matrix κ κ ℂ := (hh.eigenvectorUnitary : Matrix κ κ ℂ) with hU
  have hUu : star U * U = 1 := Unitary.star_mul_self_of_mem hh.eigenvectorUnitary.2
  refine ⟨hh.eigenvalues k0, fun s => U s k0, hG.eigenvalues_nonneg k0, ?_, ?_, ?_⟩
  · have := congrFun (congrFun hUu k0) k0
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at this
    simpa [dotProduct] using this
  · intro z
    have h := quad_cfc hh id z
    rw [cfc_id ℝ G] at h
    have h1 := quad_cfc hh (fun _ => 1) z
    rw [cfc_const_one ℝ G, one_mulVec] at h1
    rw [h, h1, Complex.re_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [Complex.ofReal_re, id, one_mul]
    exact mul_le_mul_of_nonneg_right (hk0 k (Finset.mem_univ k)) (sq_nonneg _)
  · intro z
    have h := quad_cfc hh id z
    rw [cfc_id ℝ G] at h
    rw [h, Complex.re_sum]
    simp only [Complex.ofReal_re, id]
    have hc : star (fun s => U s k0) ⬝ᵥ z =
        (star (hh.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ z) k0 := by
      simp [U, dotProduct, mulVec, Matrix.star_apply]
    rw [hc]
    exact Finset.single_le_sum
      (f := fun k => hh.eigenvalues k * ‖(star (hh.eigenvectorUnitary : Matrix κ κ ℂ) *ᵥ z) k‖ ^ 2)
      (fun k _ => mul_nonneg (hG.eigenvalues_nonneg k) (sq_nonneg _)) (Finset.mem_univ k0)

/-- the real vector of a complex vector -/
noncomputable def realOf (u : κ → ℂ) : EuclideanSpace ℝ (κ × Fin 2) :=
  WithLp.toLp 2 (fun p : κ × Fin 2 => if p.2 = 0 then (u p.1).re else (u p.1).im)

lemma zOf_dot_re (u : κ → ℂ) (y : EuclideanSpace ℝ (κ × Fin 2)) :
    (star u ⬝ᵥ RenyiGapFreeGirth.zOf y).re = ⟪y, realOf u⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [dotProduct, Complex.re_sum, RenyiGapFreeGirth.zOf, realOf, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

lemma norm_sq_euclid {η : Type*} [Fintype η] (y : EuclideanSpace ℝ η) :
    ‖y‖ ^ 2 = ∑ p, (y.ofLp p) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun p _ => sq_nonneg _)]
  simp

lemma realOf_norm (u : κ → ℂ) (hu : star u ⬝ᵥ u = 1) : ‖realOf u‖ = 1 := by
  have h2 : ‖realOf u‖ ^ 2 = 1 := by
    rw [norm_sq_euclid, Fintype.sum_prod_type]
    simp only [realOf, Fin.sum_univ_two]
    have h := congrArg Complex.re hu
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.one_re] at h
    rw [← h]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp; ring
  have := norm_nonneg (realOf u)
  nlinarith [sq_nonneg (‖realOf u‖ - 1)]

lemma zOf_unit (y : EuclideanSpace ℝ (κ × Fin 2)) (hy : ‖y‖ = 1) :
    star (RenyiGapFreeGirth.zOf y) ⬝ᵥ RenyiGapFreeGirth.zOf y = 1 := by
  have h2 := norm_sq_euclid y
  rw [hy, Fintype.sum_prod_type] at h2
  simp only [Fin.sum_univ_two, one_pow] at h2
  apply Complex.ext
  · simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, Complex.one_re, RenyiGapFreeGirth.zOf]
    rw [h2]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp; ring
  · simp only [dotProduct, Complex.im_sum, Pi.star_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.one_im, RenyiGapFreeGirth.zOf]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp; ring

end L62
end sec_Gram

open Matrix MeasureTheory
open scoped ComplexOrder RealInnerProductSpace
open RenyiGapFreeGirth

namespace L62

lemma quad_smul {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (ψ : ι → ℂ) (s : ℝ) :
    star ((s : ℂ) • ψ) ⬝ᵥ (M *ᵥ ((s : ℂ) • ψ)) = ((s ^ 2 : ℝ) : ℂ) * (star ψ ⬝ᵥ (M *ᵥ ψ)) := by
  rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
  simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  push_cast; ring

lemma star_dot_self_eq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    star ψ ⬝ᵥ ψ = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.conj_mul']

lemma herm_quad_nonneg {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (ψ : ι → ℂ)
    (h : 0 ≤ (star ψ ⬝ᵥ (M *ᵥ ψ)).re) : 0 ≤ star ψ ⬝ᵥ (M *ᵥ ψ) := by
  rw [Complex.nonneg_iff]
  refine ⟨h, ?_⟩
  have := hM.im_star_dotProduct_mulVec_self ψ
  exact this.symm

lemma continuous_zOf {κ : Type*} [Fintype κ] :
    Continuous (fun y : EuclideanSpace ℝ (κ × Fin 2) => zOf y) := by
  refine continuous_pi fun s => ?_
  have h0 : Continuous (fun y : EuclideanSpace ℝ (κ × Fin 2) => y.ofLp (s, 0)) :=
    (continuous_apply (s, 0)).comp (PiLp.continuous_ofLp 2 _)
  have h1 : Continuous (fun y : EuclideanSpace ℝ (κ × Fin 2) => y.ofLp (s, 1)) :=
    (continuous_apply (s, 1)).comp (PiLp.continuous_ofLp 2 _)
  exact (Complex.continuous_ofReal.comp h0).add
    (continuous_const.mul (Complex.continuous_ofReal.comp h1))

lemma continuous_testL {ι κ : Type*} [Fintype ι] [Fintype κ] (W : κ → Matrix ι ι ℝ) :
    Continuous (fun z : κ → ℂ => testL W z) := by
  unfold testL
  exact continuous_finsetSum _ fun s _ => (continuous_apply s).smul continuous_const

lemma numeric_K (D m : ℕ) (hD : 21 ≤ D) (hm : 384 * (D - 1) ≤ m) :
    1 ≤ (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * ((2048 / 2079) * (33 / 32) * (255 / 256) ^ 2) ^ m := by
  set q : ℝ := (2048 / 2079) * (33 / 32) * (255 / 256) ^ 2 with hq
  have hq1 : 1 ≤ q := by rw [hq]; norm_num
  have hq384 : 4 ≤ q ^ 384 := by
    have h := one_add_le_pow_of_two_add_nonneg (a := q - 1) (by linarith) 384
    rw [show 1 + (q - 1) = q by ring] at h
    have : (3 : ℝ) ≤ (384 : ℕ) * (q - 1) := by rw [hq]; norm_num
    linarith
  have hqm : (4 : ℝ) ^ (D - 1) ≤ q ^ m := by
    calc (4 : ℝ) ^ (D - 1) ≤ (q ^ 384) ^ (D - 1) := pow_le_pow_left₀ (by norm_num) hq384 _
      _ = q ^ (384 * (D - 1)) := by rw [← pow_mul]
      _ ≤ q ^ m := pow_le_pow_right₀ hq1 hm
  have hD1 : D = (D - 1) + 1 := by omega
  have h196 : (196 : ℝ) ≤ (256 / 196) ^ (D - 1) := by
    calc (196 : ℝ) ≤ (256 / 196) ^ 20 := by norm_num
      _ ≤ (256 / 196) ^ (D - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e1 : (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * (4 : ℝ) ^ (D - 1) =
      (256 / 196) ^ (D - 1) / 196 := by
    rw [pow_mul, hD1, pow_succ]
    simp only [Nat.add_sub_cancel]
    rw [show (256 / 196 : ℝ) ^ (D - 1) = ((2 : ℝ) ^ 6) ^ (D - 1) * 4 ^ (D - 1) * (1 / 196) ^ (D - 1) by
      rw [← mul_pow, ← mul_pow]; norm_num]
    ring
  have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D := by positivity
  calc (1 : ℝ) ≤ (256 / 196) ^ (D - 1) / 196 := by rw [le_div_iff₀ (by norm_num)]; linarith
    _ = (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * (4 : ℝ) ^ (D - 1) := e1.symm
    _ ≤ (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * q ^ m := mul_le_mul_of_nonneg_left hqm h0

theorem gram_penalty {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (W : κ → Matrix ι ι ℝ) (cC : ℂ) (a : ℝ) (hcC : cC = (a : ℂ)) (ha : 0 < a) (b : ℝ)
    (hab : 33 / 32 * a ≤ b) (m D : ℕ) (hD : Fintype.card κ = D) (hD21 : 21 ≤ D)
    (hm : 384 * (D - 1) ≤ m) (α : ℝ) (hα : α = 2 ^ (6 * (D - 1)) * (2048 / 2079) ^ m) :
    ((α : ℂ) • sphereAvg (ι := κ × Fin 2) fun y =>
        ((cC⁻¹ • ((testL W (zOf y))ᴴ * testL W (zOf y))) ^ m)).PosSemidef ∧
      ∀ z : κ → ℂ, ∑ s, ‖z s‖ ^ 2 = 1 →
        LoewnerLE ((testL W z)ᴴ * testL W z)
          ((b : ℂ) • (1 + (α : ℂ) • sphereAvg (ι := κ × Fin 2) fun y =>
            ((cC⁻¹ • ((testL W (zOf y))ᴴ * testL W (zOf y))) ^ m))) := by
  set R : Matrix ι ι ℂ := (α : ℂ) • sphereAvg (ι := κ × Fin 2) fun y =>
    ((cC⁻¹ • ((testL W (zOf y))ᴴ * testL W (zOf y))) ^ m) with hRdef
  have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have : Fact (1 ≤ Fintype.card (κ × Fin 2)) := ⟨by rw [Fintype.card_prod]; simp; omega⟩
  set σ := sphereMeasure (κ × Fin 2) with hσ
  set M : EuclideanSpace ℝ (κ × Fin 2) → Matrix ι ι ℂ := fun y =>
    cC⁻¹ • ((testL W (zOf y))ᴴ * testL W (zOf y)) with hMdef
  have hcinv : cC⁻¹ = ((a⁻¹ : ℝ) : ℂ) := by rw [hcC, Complex.ofReal_inv]
  have hMpsd : ∀ y, (M y).PosSemidef := by
    intro y
    simp only [M]
    rw [hcinv]
    exact (posSemidef_conjTranspose_mul_self _).smul
      (Complex.zero_le_real.mpr (inv_nonneg.mpr ha.le))
  have hMc : Continuous (fun y => (M y) ^ m) := by
    have hL : Continuous (fun y : EuclideanSpace ℝ (κ × Fin 2) => testL W (zOf y)) :=
      (continuous_testL W).comp continuous_zOf
    have h2 : Continuous M := (continuous_const_smul cC⁻¹).comp (hL.matrix_conjTranspose.matrix_mul hL)
    exact h2.pow m
  have hquad : ∀ ψ : ι → ℂ, star ψ ⬝ᵥ (R *ᵥ ψ) =
      (α : ℂ) * ∫ y, star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ) ∂σ := by
    intro ψ
    simp only [R]
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, quad_sphereAvg _ hMc]
  have hPint : ∀ ψ : ι → ℂ, Integrable
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (κ × Fin 2)) 1 =>
        star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ)) σ := by
    intro ψ
    apply integrable_sphere
    exact continuous_const.dotProduct ((hMc.comp continuous_subtype_val).matrix_mulVec continuous_const)
  have hquadre : ∀ ψ : ι → ℂ, (star ψ ⬝ᵥ (R *ᵥ ψ)).re =
      α * ∫ y, (star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ)).re ∂σ := by
    intro ψ
    rw [hquad ψ, Complex.re_ofReal_mul]
    congr 1
    exact (integral_re (hPint ψ)).symm
  have hFnn : ∀ (ψ : ι → ℂ) (y : EuclideanSpace ℝ (κ × Fin 2)),
      0 ≤ (star ψ ⬝ᵥ ((M y) ^ m *ᵥ ψ)).re :=
    fun ψ y => ((hMpsd y).pow m).re_dotProduct_nonneg ψ
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  have hRnn : ∀ ψ : ι → ℂ, 0 ≤ (star ψ ⬝ᵥ (R *ᵥ ψ)).re := by
    intro ψ
    rw [hquadre ψ]
    exact mul_nonneg hα0 (integral_nonneg fun y => hFnn ψ _)
  have hRherm : R.IsHermitian := by
    show IsSelfAdjoint ((α : ℂ) • sphereAvg (ι := κ × Fin 2) fun y => (M y) ^ m)
    rw [Complex.coe_smul]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _)
      (herm_sphereAvg (fun y => (M y) ^ m) fun y => ((hMpsd y).pow m).isHermitian)
  have hRpsd : R.PosSemidef :=
    posSemidef_iff_dotProduct_mulVec.mpr ⟨hRherm, fun ψ => herm_quad_nonneg hRherm ψ (hRnn ψ)⟩
  have hb0 : 0 < b := by nlinarith
  -- the scalar estimate for unit vectors
  have key : ∀ ψ : ι → ℂ, star ψ ⬝ᵥ ψ = 1 → ∀ z : κ → ℂ, ∑ s, ‖z s‖ ^ 2 = 1 →
      (star ψ ⬝ᵥ (((testL W z)ᴴ * testL W z) *ᵥ ψ)).re ≤ b * (1 + (star ψ ⬝ᵥ (R *ᵥ ψ)).re) := by
    intro ψ hψ z hz
    have hGpsd : ((gramA W ψ)ᴴ * gramA W ψ).PosSemidef := posSemidef_conjTranspose_mul_self _
    obtain ⟨lam, u, hlam0, hu1, hup, hlow⟩ := eig_bounds _ hGpsd
    have hzz : (star z ⬝ᵥ z).re = 1 := by rw [star_dot_self_eq, hz]; simp
    have hLle : (star ψ ⬝ᵥ (((testL W z)ᴴ * testL W z) *ᵥ ψ)).re ≤ lam := by
      rw [quad_gram]
      have := hup z
      rwa [hzz, mul_one] at this
    suffices hl : lam ≤ b * (1 + (star ψ ⬝ᵥ (R *ᵥ ψ)).re) from hLle.trans hl
    have hR := hRnn ψ
    by_cases hlb : lam ≤ b
    · nlinarith
    rw [not_le] at hlb
    set uh := realOf u with huh
    have huh1 : ‖uh‖ = 1 := realOf_norm u hu1
    set L0 : ℝ := (a⁻¹ * (lam * (255 / 256) ^ 2)) ^ m with hL0
    have hL00 : 0 ≤ L0 := by positivity
    have hcapF : ∀ y ∈ cap uh,
        L0 ≤ (star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ)).re := by
      intro y hy
      have hdot : (255 / 256 : ℝ) ≤ (star u ⬝ᵥ zOf (y : EuclideanSpace ℝ (κ × Fin 2))).re := by
        rw [zOf_dot_re]; exact hy
      have hnorm : (255 / 256 : ℝ) ≤ ‖star u ⬝ᵥ zOf (y : EuclideanSpace ℝ (κ × Fin 2))‖ :=
        hdot.trans (Complex.re_le_norm _)
      have hG1 : lam * (255 / 256) ^ 2 ≤ (star ψ ⬝ᵥ (((testL W (zOf (y : EuclideanSpace ℝ (κ × Fin 2))))ᴴ *
          testL W (zOf (y : EuclideanSpace ℝ (κ × Fin 2)))) *ᵥ ψ)).re := by
        rw [quad_gram]
        have h1 := hlow (zOf (y : EuclideanSpace ℝ (κ × Fin 2)))
        have h2 : (255 / 256 : ℝ) ^ 2 ≤ ‖star u ⬝ᵥ zOf (y : EuclideanSpace ℝ (κ × Fin 2))‖ ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hnorm 2
        nlinarith
      have hM1 : a⁻¹ * (lam * (255 / 256) ^ 2) ≤
          (star ψ ⬝ᵥ (M (y : EuclideanSpace ℝ (κ × Fin 2)) *ᵥ ψ)).re := by
        simp only [M]
        rw [hcinv, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
        exact mul_le_mul_of_nonneg_left hG1 (inv_nonneg.mpr ha.le)
      have hJ := jensen_pow (hMpsd (y : EuclideanSpace ℝ (κ × Fin 2))) m ψ hψ
      calc L0 = (a⁻¹ * (lam * (255 / 256) ^ 2)) ^ m := rfl
        _ ≤ ((star ψ ⬝ᵥ (M (y : EuclideanSpace ℝ (κ × Fin 2)) *ᵥ ψ)).re) ^ m :=
          pow_le_pow_left₀ (by positivity) hM1 m
        _ ≤ _ := hJ
    have hFint : Integrable
        (fun y : Metric.sphere (0 : EuclideanSpace ℝ (κ × Fin 2)) 1 =>
          (star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ)).re) σ := (hPint ψ).re
    have hind : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (κ × Fin 2)) 1,
        (cap uh).indicator (fun _ => L0) y ≤
          (star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ)).re := by
      intro y
      by_cases h : y ∈ cap uh
      · rw [Set.indicator_of_mem h]; exact hcapF y h
      · rw [Set.indicator_of_notMem h]; exact hFnn ψ _
    have hint_le := integral_mono ((integrable_const L0).indicator (cap_measurable uh)) hFint hind
    rw [integral_indicator_const L0 (cap_measurable uh), smul_eq_mul] at hint_le
    have hcard : Fintype.card (κ × Fin 2) = D * 2 := by rw [Fintype.card_prod, hD]; simp
    have hcapm : (1 / 14 : ℝ) ^ (D * 2) ≤ σ.real (cap uh) := by
      have h1 := cap_measure (by rw [hcard]; omega) uh huh1
      rw [hcard] at h1
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h1
    have hlow2 : (1 / 14 : ℝ) ^ (D * 2) * L0 ≤
        ∫ y, (star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ)).re ∂σ :=
      le_trans (mul_le_mul_of_nonneg_right hcapm hL00) hint_le
    -- numerics
    set x : ℝ := lam / b with hx
    have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hb0]; linarith
    have hlamx : lam = b * x := by rw [hx]; field_simp
    have hab' : 33 / 32 ≤ a⁻¹ * b := by
      rw [inv_mul_eq_div, le_div_iff₀ ha]; linarith
    set q : ℝ := (2048 / 2079) * (33 / 32) * (255 / 256) ^ 2 with hq
    have hstep : (q * x) ^ m ≤ (2048 / 2079 : ℝ) ^ m * L0 := by
      rw [hL0, ← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      rw [hq, hlamx]
      have : (33 / 32 : ℝ) * x ≤ a⁻¹ * b * x := mul_le_mul_of_nonneg_right hab' (by linarith)
      nlinarith
    have hxm : q ^ m * x ≤ (q * x) ^ m := by
      rw [mul_pow q x m]
      have hm0 : m ≠ 0 := by omega
      exact mul_le_mul_of_nonneg_left (le_self_pow₀ hx1 hm0) (by positivity)
    have hK := numeric_K D m hD21 hm
    have hfin : x ≤ α * ((1 / 14 : ℝ) ^ (D * 2) * L0) := by
      have e : α * ((1 / 14 : ℝ) ^ (D * 2) * L0) =
          (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * ((2048 / 2079 : ℝ) ^ m * L0) := by
        rw [hα, show (1 / 14 : ℝ) ^ (D * 2) = (1 / 196) ^ D by rw [mul_comm, pow_mul]; norm_num]
        ring
      rw [e]
      have h0 : (0 : ℝ) ≤ (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D := by positivity
      calc x = 1 * x := (one_mul x).symm
        _ ≤ ((2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * q ^ m) * x :=
          mul_le_mul_of_nonneg_right hK (by linarith)
        _ = (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * (q ^ m * x) := by ring
        _ ≤ (2 : ℝ) ^ (6 * (D - 1)) * (1 / 196) ^ D * ((2048 / 2079 : ℝ) ^ m * L0) :=
          mul_le_mul_of_nonneg_left (hxm.trans hstep) h0
    rw [hquadre ψ]
    have h3 : x ≤ α * ∫ y, (star ψ ⬝ᵥ ((M (y : EuclideanSpace ℝ (κ × Fin 2))) ^ m *ᵥ ψ)).re ∂σ :=
      hfin.trans (mul_le_mul_of_nonneg_left hlow2 hα0)
    rw [hlamx]
    nlinarith
  -- homogeneity in ψ
  have key' : ∀ ψ : ι → ℂ, ∀ z : κ → ℂ, ∑ s, ‖z s‖ ^ 2 = 1 →
      (star ψ ⬝ᵥ (((testL W z)ᴴ * testL W z) *ᵥ ψ)).re ≤
        b * ((star ψ ⬝ᵥ ψ).re + (star ψ ⬝ᵥ (R *ᵥ ψ)).re) := by
    intro ψ z hz
    set N : ℝ := ∑ i, ‖ψ i‖ ^ 2 with hNdef
    have hN : star ψ ⬝ᵥ ψ = (N : ℂ) := star_dot_self_eq ψ
    have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
    rcases hN0.eq_or_lt with h0 | hpos
    · have hψ0 : ψ = 0 := by
        funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖ψ i‖)).mp h0.symm i
          (Finset.mem_univ i)
        simpa using this
      subst hψ0
      simp
    · set sc : ℝ := (Real.sqrt N)⁻¹ with hsc
      have hsq : sc ^ 2 = N⁻¹ := by
        rw [hsc, inv_pow, Real.sq_sqrt hN0]
      set φ : ι → ℂ := (sc : ℂ) • ψ with hφ
      have hφ1 : star φ ⬝ᵥ φ = 1 := by
        have := quad_smul (1 : Matrix ι ι ℂ) ψ sc
        rw [one_mulVec, one_mulVec] at this
        rw [hφ, this, hN, hsq, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]
      have hk := key φ hφ1 z hz
      rw [hφ, quad_smul, quad_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, hsq] at hk
      rw [hN, Complex.ofReal_re]
      have := mul_le_mul_of_nonneg_left hk hpos.le
      have e1 : N * (N⁻¹ * (star ψ ⬝ᵥ (((testL W z)ᴴ * testL W z) *ᵥ ψ)).re) =
          (star ψ ⬝ᵥ (((testL W z)ᴴ * testL W z) *ᵥ ψ)).re := by
        field_simp
      have e2 : N * (b * (1 + N⁻¹ * (star ψ ⬝ᵥ (R *ᵥ ψ)).re)) =
          b * (N + (star ψ ⬝ᵥ (R *ᵥ ψ)).re) := by
        field_simp
      linarith
  have hbR : ((b : ℂ) • (1 + R)).IsHermitian := by
    show IsSelfAdjoint ((b : ℂ) • (1 + R))
    rw [Complex.coe_smul]
    exact IsSelfAdjoint.smul (IsSelfAdjoint.all _) (isHermitian_one.add hRherm)
  refine ⟨hRpsd, fun z hz => ?_⟩
  show ((b : ℂ) • (1 + R) - (testL W z)ᴴ * testL W z).PosSemidef
  have hH : ((b : ℂ) • (1 + R) - (testL W z)ᴴ * testL W z).IsHermitian :=
    hbR.sub (isHermitian_conjTranspose_mul_self _)
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hH, fun ψ => herm_quad_nonneg hH ψ ?_⟩
  rw [sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.re_ofReal_mul, add_mulVec, one_mulVec, dotProduct_add, Complex.add_re]
  have := key' ψ z hz
  linarith

end L62

/-- **Lemma 6.2 (A spherical Gram penalty)**, arXiv:2610.06533v1, p. 31. -/
theorem solution (p0 : ℝ) (hp0 : 0 < p0) (r : ℕ) (hr : 1 ≤ r) :
    (RInf p0 r).PosSemidef ∧
      ∀ z : Br 2048 8 r → ℂ, ∑ s, ‖z s‖ ^ 2 = 1 →
        LoewnerLE ((testL (Wpar p0 r) z)ᴴ * testL (Wpar p0 r) z)
          ((Brr r : ℂ) • (1 + RInf p0 r)) := by
  have hcard : Fintype.card (Br 2048 8 r) = Dpar r := by
    simp [Br, Letter, Dpar, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, pow_mul]
  have hD21 : 21 ≤ Dpar r := by
    unfold Dpar
    have : 2 ^ 15 ≤ 2 ^ (15 * r) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hm : 384 * (Dpar r - 1) ≤ mPar p0 r := by
    unfold mPar hPar
    have := le_max_right ⌈(((4 * dpar r + tPar p0 r + 3 : ℕ) : ℝ) / 16)⌉₊ (6 * (Dpar r - 1) + tPar p0 r)
    omega
  have hab : 33 / 32 * (32 : ℝ) ^ r ≤ Brr r := by
    unfold Brr
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have h1 : (32 : ℝ) ^ k ≤ 34 ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
    have h2 : (1 : ℝ) ≤ 32 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ, pow_succ]
    nlinarith
  exact L62.gram_penalty (Wpar p0 r) ((32 : ℂ) ^ r) ((32 : ℝ) ^ r) (by push_cast; rfl)
    (by positivity) (Brr r) hab (mPar p0 r) (Dpar r) hcard hD21 hm (alphaInf p0 r) rfl
