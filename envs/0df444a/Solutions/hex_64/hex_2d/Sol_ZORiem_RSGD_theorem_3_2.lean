-- Prove2me | solution 1 for ZORiem.RSGD.theorem_3_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:44:28.504767+00:00
-- url     : https://prove2.me/submissions/db5d4426-84ab-4ec4-9214-5371e4bafe6f

import Mathlib
import Definitions.hex_7c.hex_56.Def_ProjLikeRetr_Retractor_IsSubmanifold
import Definitions.hex_35.hex_30.Def_ProjLikeRetr_Retractor_tangentBundle
import Definitions.hex_e8.hex_4e.Def_ZORiem_RGD_IsRetraction
import Definitions.hex_6b.hex_5d.Def_ZORiem_RGD_rgrad
import Definitions.hex_17.hex_04.Def_ZORiem_RSGD_iterate

open MeasureTheory ProbabilityTheory ProjLikeRetr.Retractor
open scoped InnerProductSpace ENNReal
open Filter Topology
open scoped RealInnerProductSpace

theorem tc_coord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : F →L[ℝ] ℝ)
    (S : Set F) (z : F) (hz : ℓ z = 0) (hS : ∀ s ∈ S, ℓ s = 0) :
    ∀ y ∈ tangentConeAt ℝ S z, ℓ y = 0 := by
  intro y hy
  obtain ⟨α, l, hl, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hy
  have h1 : Tendsto (fun n => ℓ (c n • d n)) l (𝓝 (ℓ y)) := (ℓ.continuous.tendsto y).comp hcd
  have h2 : ∀ᶠ n in l, ℓ (c n • d n) = 0 := by
    filter_upwards [hds] with n hn
    have := hS _ hn
    rw [map_add, hz, zero_add] at this
    rw [map_smul, this, smul_zero]
  have h3 : Tendsto (fun n => ℓ (c n • d n)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (h2.mono fun n hn => hn.symm)
  exact tendsto_nhds_unique h1 h3

theorem tangent_finrank_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M) (x : E) (hx : x ∈ M) :
    Module.finrank ℝ (tangentSpace M x) ≤ d := by
  obtain ⟨hd, hxM, φ, hxs, hφ, hφ', hM'⟩ := hM x hx
  have hdiff : DifferentiableAt ℝ φ x :=
    ((hφ.differentiableOn (by norm_num)) x hxs).differentiableAt (φ.open_source.mem_nhds hxs)
  set L := fderiv ℝ φ x with hL
  have hφx : φ x ∈ φ.target := φ.map_source hxs
  have hdiff' : DifferentiableAt ℝ φ.symm (φ x) :=
    ((hφ'.differentiableOn (by norm_num)) (φ x) hφx).differentiableAt (φ.open_target.mem_nhds hφx)
  have hcomp : HasFDerivAt (φ.symm ∘ φ) ((fderiv ℝ φ.symm (φ x)).comp L) x :=
    HasFDerivAt.comp x hdiff'.hasFDerivAt hdiff.hasFDerivAt
  have hid : HasFDerivAt (φ.symm ∘ φ) (ContinuousLinearMap.id ℝ E) x := by
    refine (hasFDerivAt_id x).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hxs] with y hy
    simp [φ.left_inv hy]
  have hLinj : ∀ v, fderiv ℝ φ.symm (φ x) (L v) = v := by
    intro v
    have := hcomp.unique hid
    exact congrArg (fun A => A v) this
  -- tangent vectors have vanishing last coordinates
  have hcone : ∀ y ∈ tangentConeAt ℝ M x, ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val →
      (L y) i = 0 := by
    intro y hy i hi
    have hy' : y ∈ tangentConeAt ℝ (M ∩ φ.source) x := by
      rw [tangentConeAt_inter_nhds (φ.open_source.mem_nhds hxs)]; exact hy
    have hf : HasFDerivWithinAt φ L (M ∩ φ.source) x := hdiff.hasFDerivAt.hasFDerivWithinAt
    have hm := hf.mapsTo_tangent_cone hy'
    refine tc_coord (EuclideanSpace.proj i) (φ '' (M ∩ φ.source)) (φ x) ?_ ?_ _ hm
    · have : x ∈ M ∩ φ.source ∧ _ := ⟨⟨hxM, hxs⟩, trivial⟩
      have h2 := (hM' ▸ (show x ∈ M ∩ φ.source from ⟨hxM, hxs⟩))
      exact h2.2 i hi
    · rintro _ ⟨s, hs, rfl⟩
      have h2 := (hM' ▸ hs)
      exact h2.2 i hi
  have hT : ∀ v ∈ tangentSpace M x, ∀ i : Fin (Module.finrank ℝ E), d ≤ i.val → (L v) i = 0 := by
    intro v hv i hi
    unfold tangentSpace at hv
    induction hv using Submodule.span_induction with
    | mem y hy => exact hcone y hy i hi
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul a b _ hb => simp [hb]
  let Λ : tangentSpace M x →ₗ[ℝ] (Fin d → ℝ) :=
    LinearMap.pi fun j : Fin d =>
      ((EuclideanSpace.proj (⟨j.val, lt_of_lt_of_le j.isLt hd⟩ : Fin (Module.finrank ℝ E))).toLinearMap
        ∘ₗ L.toLinearMap) ∘ₗ (tangentSpace M x).subtype
  have hinj : Function.Injective Λ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : L (v : E) = 0 := by
      ext i
      by_cases hi : i.val < d
      · have := congrFun hv ⟨i.val, hi⟩
        simpa [Λ] using this
      · simpa using hT v v.2 i (not_lt.mp hi)
    have := hLinj (v : E)
    rw [h0, map_zero] at this
    exact Subtype.ext this.symm
  simpa using LinearMap.finrank_le_finrank_of_injective hinj


namespace ZMom

lemma dos_hasDeriv (p p' : ℝ → ℝ) (h : ∀ t, HasDerivAt p (p' t) t) :
    deriv (fun t => p t * Real.exp (t ^ 2 / 2))
      = fun t => (p' t + p t * t) * Real.exp (t ^ 2 / 2) := by
  funext t
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t :=
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun t => p t * Real.exp (t ^ 2 / 2)) _ t := (h t).mul h2.exp
  rw [h3.deriv]
  ring

lemma dos_mgf :
    mgf (fun x : ℝ => x) (gaussianReal 0 1) = fun t => 1 * Real.exp (t ^ 2 / 2) := by
  rw [mgf_fun_id_gaussianReal]
  funext t
  simp

lemma dos_d1 : deriv (fun t : ℝ => 1 * Real.exp (t ^ 2 / 2))
    = fun t => t * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1)
  rw [this]
  funext t
  ring

lemma dos_d2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2))
    = fun t => (1 + t ^ 2) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id t)
  rw [this]
  funext t
  ring

lemma dos_d3 : deriv (fun t : ℝ => (1 + t ^ 2) * Real.exp (t ^ 2 / 2))
    = fun t => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 1 + t ^ 2) (fun t => 2 * t)
    (fun t => ((hasDerivAt_pow 2 t).const_add 1).congr_deriv (by norm_num))
  rw [this]
  funext t
  ring

lemma dos_d4 : deriv (fun t : ℝ => (3 * t + t ^ 3) * Real.exp (t ^ 2 / 2))
    = fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 3 * t + t ^ 3) (fun t => 3 + 3 * t ^ 2)
    (fun t => (((hasDerivAt_id t).const_mul 3).add (hasDerivAt_pow 3 t)).congr_deriv
      (by norm_num))
  rw [this]
  funext t
  ring

lemma dos_d5 : deriv (fun t : ℝ => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2))
    = fun t => (15 * t + 10 * t ^ 3 + t ^ 5) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 3 + 6 * t ^ 2 + t ^ 4) (fun t => 12 * t + 4 * t ^ 3)
    (fun t => ((((hasDerivAt_pow 2 t).const_mul 6).const_add 3).add (hasDerivAt_pow 4 t)).congr_deriv
      (by norm_num; ring))
  rw [this]
  funext t
  ring

lemma dos_d6 : deriv (fun t : ℝ => (15 * t + 10 * t ^ 3 + t ^ 5) * Real.exp (t ^ 2 / 2))
    = fun t => (15 + 45 * t ^ 2 + 15 * t ^ 4 + t ^ 6) * Real.exp (t ^ 2 / 2) := by
  have := dos_hasDeriv (fun t => 15 * t + 10 * t ^ 3 + t ^ 5) (fun t => 15 + 30 * t ^ 2 + 5 * t ^ 4)
    (fun t => ((((hasDerivAt_id t).const_mul 15).add ((hasDerivAt_pow 3 t).const_mul 10)).add
      (hasDerivAt_pow 5 t)).congr_deriv (by norm_num; ring))
  rw [this]
  funext t
  ring

lemma dos_m2 : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 2
  rw [dos_mgf, iteratedDeriv_succ', dos_d1, iteratedDeriv_one, dos_d2] at h
  simp at h
  rw [← h]

lemma dos_m4 : ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 4
  rw [dos_mgf, iteratedDeriv_succ', dos_d1, iteratedDeriv_succ', dos_d2,
    iteratedDeriv_succ', dos_d3, iteratedDeriv_one, dos_d4] at h
  simp at h
  rw [← h]

lemma dos_m6 : ∫ x, x ^ 6 ∂(gaussianReal 0 1) = 15 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) 6
  rw [dos_mgf, iteratedDeriv_succ', dos_d1, iteratedDeriv_succ', dos_d2,
    iteratedDeriv_succ', dos_d3, iteratedDeriv_succ', dos_d4, iteratedDeriv_succ', dos_d5,
    iteratedDeriv_one, dos_d6] at h
  simp at h
  rw [← h]

lemma dos_int_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) :=
  integrable_pow_of_mem_interior_integrableExpSet (X := fun x : ℝ => x) (by simp) k


section gen
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma gm_int_norm_pow (k : ℕ) (hk : k ≠ 0) :
    Integrable (fun v : F => ‖v‖ ^ k) (stdGaussian F) := by
  have := (IsGaussian.memLp_id (stdGaussian F) (k : ENNReal) (by simp)).integrable_norm_pow hk
  simpa using this

lemma gm_cov (g y : F) : ∫ z, ⟪g, z⟫ * ⟪y, z⟫ ∂(stdGaussian F) = ⟪g, y⟫ := by
  have hμ : MemLp id 2 (stdGaussian F) := IsGaussian.memLp_two_id
  have h := covarianceBilin_apply hμ g y
  rw [covarianceBilin_stdGaussian] at h
  have h0 : ∫ z, id z ∂(stdGaussian F) = 0 := integral_id_stdGaussian
  simp only [h0, sub_zero] at h
  rw [← h]
  exact innerSL_apply_apply ℝ g y

lemma gm_main6 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) (i0 : ι) :
    ∫ u, ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 4 ∂(stdGaussian F)
      = ((Fintype.card ι : ℝ) + 2) * ((Fintype.card ι : ℝ) + 4) := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map (Measurable.aemeasurable (by fun_prop))
    (by fun_prop : Continuous fun u : F => ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 4).aestronglyMeasurable]
  let e : ι → ι → ι → ℕ := fun j k i =>
    ((if i = i0 then 2 else 0) + (if i = j then 2 else 0)) + (if i = k then 2 else 0)
  have key : ∀ x : ι → ℝ, ⟪b i0, ∑ i, x i • b i⟫ ^ 2 * ‖∑ i, x i • b i‖ ^ 4
      = ∑ j, ∑ k, ∏ i, x i ^ (e j k i) := by
    intro x
    have hn : ‖∑ i, x i • b i‖ ^ 2 = ∑ j, x j ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [sq]
    have h4 : ‖∑ i, x i • b i‖ ^ 4 = (∑ j, x j ^ 2) * (∑ k, x k ^ 2) := by
      rw [← hn]; ring
    rw [b.orthonormal.inner_right_fintype, h4, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, if_true]
    ring
  simp_rw [key]
  have hint : ∀ j k, Integrable (fun x : ι → ℝ => ∏ i, x i ^ (e j k i))
      (Measure.pi fun _ => gaussianReal 0 1) :=
    fun j k => Integrable.fintype_prod (fun i => dos_int_pow _)
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (fun k _ => hint j k))]
  simp_rw [integral_finsetSum _ (fun k _ => hint _ k)]
  have hprod : ∀ j k, ∫ x : ι → ℝ, ∏ i, x i ^ (e j k i) ∂(Measure.pi fun _ => gaussianReal 0 1)
      = ∏ i, ∫ t, t ^ (e j k i) ∂(gaussianReal 0 1) :=
    fun j k => integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ (e j k i))
  simp_rw [hprod]
  have hval : ∀ j k, ∏ i, ∫ t, t ^ (e j k i) ∂(gaussianReal 0 1)
      = 1 + 2 * (if j = i0 then 1 else 0) + 2 * (if k = i0 then 1 else 0)
        + 2 * (if j = k then 1 else 0) + 8 * (if j = i0 ∧ k = i0 then 1 else 0) := by
    intro j k
    by_cases hj : j = i0 <;> by_cases hk : k = i0
    · rw [hj, hk]
      rw [Finset.prod_eq_single i0]
      · simp [e, dos_m6]; norm_num
      · intro i _ hi
        simp [e, hi]
      · simp
    · rw [hj]
      rw [Finset.prod_eq_mul i0 k (Ne.symm hk)]
      · simp [e, dos_m4, dos_m2, hk, Ne.symm hk]; norm_num
      · intro i _ hi
        simp [e, hi.1, hi.2]
      · simp
      · simp
    · rw [hk]
      rw [Finset.prod_eq_mul i0 j (Ne.symm hj)]
      · simp [e, dos_m4, dos_m2, hj, Ne.symm hj]; norm_num
      · intro i _ hi
        simp [e, hi.1, hi.2]
      · simp
      · simp
    · by_cases hjk : j = k
      · rw [hjk]
        rw [Finset.prod_eq_mul i0 k (Ne.symm hk)]
        · simp [e, dos_m4, dos_m2, hk, hjk, Ne.symm hk]; norm_num
        · intro i _ hi
          simp [e, hi.1, hi.2]
        · simp
        · simp
      · rw [Finset.prod_eq_one]
        · simp [hj, hk, hjk]
        · intro i _
          by_cases h1 : i = i0 <;> by_cases h2 : i = j <;> by_cases h3 : i = k <;>
            simp_all [e, dos_m2]
  simp_rw [hval]
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.sum_ite_eq', ite_and]
  ring


lemma gm_main4 {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ F) (i0 : ι) :
    ∫ u, ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 2 ∂(stdGaussian F) = (Fintype.card ι : ℝ) + 2 := by
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, integral_map (Measurable.aemeasurable (by fun_prop))
    (by fun_prop : Continuous fun u : F => ⟪b i0, u⟫ ^ 2 * ‖u‖ ^ 2).aestronglyMeasurable]
  let e : ι → ι → ℕ := fun j i => (if i = i0 then 2 else 0) + (if i = j then 2 else 0)
  have key : ∀ x : ι → ℝ, ⟪b i0, ∑ i, x i • b i⟫ ^ 2 * ‖∑ i, x i • b i‖ ^ 2
      = ∑ j, ∏ i, x i ^ (e j i) := by
    intro x
    rw [b.orthonormal.inner_right_fintype, ← real_inner_self_eq_norm_sq,
      b.orthonormal.inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, if_true, conj_trivial]
    ring
  simp_rw [key]
  rw [integral_finsetSum _ (fun j _ => Integrable.fintype_prod (fun i => dos_int_pow _))]
  have hprod : ∀ j, ∫ x : ι → ℝ, ∏ i, x i ^ (e j i) ∂(Measure.pi fun _ => gaussianReal 0 1)
      = ∏ i, ∫ t, t ^ (e j i) ∂(gaussianReal 0 1) :=
    fun j => integral_fintype_prod_eq_prod (fun i (t : ℝ) => t ^ (e j i))
  simp_rw [hprod]
  have hval : ∀ j, ∏ i, ∫ t, t ^ (e j i) ∂(gaussianReal 0 1)
      = 1 + (if j = i0 then 2 else 0) := by
    intro j
    by_cases hj : j = i0
    · subst hj
      rw [Finset.prod_eq_single j]
      · simp [e, dos_m4]; norm_num
      · intro i _ hi
        simp [e, hi]
      · simp
    · rw [Finset.prod_eq_one]
      · simp [hj]
      · intro i _
        by_cases h1 : i = i0 <;> by_cases h2 : i = j <;> simp_all [e, dos_m2]
  simp_rw [hval]
  rw [Finset.sum_add_distrib]
  simp

lemma gm_int_inner_sq (g : F) (k : ℕ) :
    Integrable (fun u : F => ⟪g, u⟫ ^ 2 * ‖u‖ ^ k) (stdGaussian F) := by
  refine ((gm_int_norm_pow (F := F) (k + 2) (by omega)).const_mul (‖g‖ ^ 2)).mono'
    (by fun_prop : Continuous fun u : F => ⟪g, u⟫ ^ 2 * ‖u‖ ^ k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  have h1 : |⟪g, u⟫| ≤ ‖g‖ * ‖u‖ := abs_real_inner_le_norm g u
  have h2 : ⟪g, u⟫ ^ 2 ≤ (‖g‖ * ‖u‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ⟪g, u⟫ ^ 2 * ‖u‖ ^ k ≤ (‖g‖ * ‖u‖) ^ 2 * ‖u‖ ^ k :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ‖g‖ ^ 2 * ‖u‖ ^ (k + 2) := by ring

lemma gm_m1 : ∫ u : F, ‖u‖ ^ 2 ∂(stdGaussian F) = (Module.finrank ℝ F : ℝ) := by
  set b := stdOrthonormalBasis ℝ F
  have h1 : ∀ u : F, ‖u‖ ^ 2 = ∑ i, ⟪b i, u⟫ ^ 2 := by
    intro u; rw [b.sum_sq_inner_right]
  simp_rw [h1]
  have hi : ∀ i, Integrable (fun u : F => ⟪b i, u⟫ ^ 2) (stdGaussian F) := by
    intro i; simpa using gm_int_inner_sq (F := F) (b i) 0
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have : ∀ i, ∫ u : F, ⟪b i, u⟫ ^ 2 ∂(stdGaussian F) = 1 := by
    intro i
    have := gm_cov (F := F) (b i) (b i)
    simp only [← sq] at this
    rw [this]; simp
  simp [this]

lemma gm_m2 : ∫ u : F, ‖u‖ ^ 4 ∂(stdGaussian F)
    = (Module.finrank ℝ F : ℝ) * ((Module.finrank ℝ F : ℝ) + 2) := by
  set b := stdOrthonormalBasis ℝ F
  have h1 : ∀ u : F, ‖u‖ ^ 4 = ∑ i, ⟪b i, u⟫ ^ 2 * ‖u‖ ^ 2 := by
    intro u; rw [← Finset.sum_mul, b.sum_sq_inner_right]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => gm_int_inner_sq (b i) 2)]
  simp [gm_main4 b]
  ring

lemma gm_m3 : ∫ u : F, ‖u‖ ^ 6 ∂(stdGaussian F)
    = (Module.finrank ℝ F : ℝ) * (((Module.finrank ℝ F : ℝ) + 2) * ((Module.finrank ℝ F : ℝ) + 4)) := by
  set b := stdOrthonormalBasis ℝ F
  have h1 : ∀ u : F, ‖u‖ ^ 6 = ∑ i, ⟪b i, u⟫ ^ 2 * ‖u‖ ^ 4 := by
    intro u; rw [← Finset.sum_mul, b.sum_sq_inner_right]; ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun i _ => gm_int_inner_sq (b i) 4)]
  simp [gm_main6 b]

lemma gm_mg (g : F) :
    ∫ u, ⟪g, u⟫ ^ 2 * ‖u‖ ^ 2 ∂(stdGaussian F)
      ≤ ((Module.finrank ℝ F : ℝ) + 4) * ‖g‖ ^ 2 := by
  classical
  by_cases hg0 : g = 0
  · simp [hg0]
  set e : F := ‖g‖⁻¹ • g with he_def
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
  have hge : g = ‖g‖ • e := by
    rw [he_def, smul_smul, mul_inv_cancel₀ hgn, one_smul]
  have hen : ‖e‖ = 1 := by
    rw [he_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgn]
  have hon : Orthonormal ℝ ((↑) : ({e} : Set F) → F) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    rw [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [hen]
  obtain ⟨u, b, hsub, hb⟩ := hon.exists_orthonormalBasis_extension
  let i0 : u := ⟨e, hsub (Set.mem_singleton e)⟩
  have hbi0 : b i0 = e := by rw [hb]
  have hcard : (Fintype.card u : ℝ) = Module.finrank ℝ F := by
    rw [Module.finrank_eq_card_basis b.toBasis]
  have h1 : ∀ v : F, ⟪g, v⟫ ^ 2 * ‖v‖ ^ 2 = ‖g‖ ^ 2 * (⟪b i0, v⟫ ^ 2 * ‖v‖ ^ 2) := by
    intro v
    rw [hbi0]
    conv_lhs => rw [hge, real_inner_smul_left]
    ring
  simp_rw [h1]
  rw [integral_const_mul, gm_main4 b i0, hcard]
  nlinarith [sq_nonneg ‖g‖]

lemma gm_mean (g : F) : ∫ u, ⟪g, u⟫ • u ∂(stdGaussian F) = g := by
  have hint : Integrable (fun u : F => ⟪g, u⟫ • u) (stdGaussian F) := by
    refine ((gm_int_norm_pow (F := F) 2 (by norm_num)).const_mul ‖g‖).mono'
      (by fun_prop : Continuous fun u : F => ⟪g, u⟫ • u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪g, u⟫| * ‖u‖ ≤ (‖g‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g u) (norm_nonneg _)
      _ = ‖g‖ * ‖u‖ ^ 2 := by ring
  refine ext_inner_left ℝ fun y => ?_
  rw [← integral_inner hint y]
  simp_rw [inner_smul_right]
  exact (gm_cov (F := F) g y).trans (real_inner_comm _ _)


lemma gm_abstract (g : F) (a : ℝ) (ha : 0 ≤ a) (ε : F → ℝ) (hε : Continuous ε)
    (hεb : ∀ v, |ε v| ≤ a * ‖v‖ ^ 2) (d : ℝ) (hd : (Module.finrank ℝ F : ℝ) ≤ d) :
    Integrable (fun v : F => (⟪g, v⟫ + ε v) • v) (stdGaussian F) ∧
    ‖∫ v, (⟪g, v⟫ + ε v) • v ∂(stdGaussian F) - g‖ ≤ a * (d + 3) ^ ((3 : ℝ) / 2) ∧
    ∫⁻ v, ENNReal.ofReal (‖(⟪g, v⟫ + ε v) • v‖ ^ 2) ∂(stdGaussian F)
      ≤ ENNReal.ofReal (2 * a ^ 2 * (d + 6) ^ 3 + 2 * (d + 4) * ‖g‖ ^ 2) := by
  set γ := stdGaussian F with hγ
  set n : ℝ := (Module.finrank ℝ F : ℝ) with hn
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hd0 : 0 ≤ d := hn0.trans hd
  -- integrability of the pieces
  have hmean_int : Integrable (fun u : F => ⟪g, u⟫ • u) γ := by
    refine ((gm_int_norm_pow (F := F) 2 (by norm_num)).const_mul ‖g‖).mono'
      (by fun_prop : Continuous fun u : F => ⟪g, u⟫ • u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪g, u⟫| * ‖u‖ ≤ (‖g‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g u) (norm_nonneg _)
      _ = ‖g‖ * ‖u‖ ^ 2 := by ring
  have hcub : Integrable (fun v : F => ‖v‖ ^ 3) γ := gm_int_norm_pow 3 (by norm_num)
  have herr_int : Integrable (fun v : F => ε v • v) γ := by
    refine (hcub.const_mul a).mono'
      (by fun_prop : Continuous fun u : F => ε u • u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |ε u| * ‖u‖ ≤ (a * ‖u‖ ^ 2) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (hεb u) (norm_nonneg _)
      _ = a * ‖u‖ ^ 3 := by ring
  have hsplit : ∀ v : F, (⟪g, v⟫ + ε v) • v = ⟪g, v⟫ • v + ε v • v := fun v => add_smul _ _ _
  have hGint : Integrable (fun v : F => (⟪g, v⟫ + ε v) • v) γ := by
    simp_rw [hsplit]; exact hmean_int.add herr_int
  refine ⟨hGint, ?_, ?_⟩
  · -- bias
    have h1 : ∫ v, (⟪g, v⟫ + ε v) • v ∂γ = g + ∫ v, ε v • v ∂γ := by
      simp_rw [hsplit]
      rw [integral_add hmean_int herr_int, gm_mean]
    rw [h1, add_sub_cancel_left]
    have hq0 : 0 < Real.sqrt (d + 3) := Real.sqrt_pos.mpr (by linarith)
    set q := Real.sqrt (d + 3) with hq
    have hqq : q ^ 2 = d + 3 := Real.sq_sqrt (by linarith)
    have hpt : ∀ v : F, ‖v‖ ^ 3 ≤ (1 / 2) * (‖v‖ ^ 4 * q⁻¹ + q * ‖v‖ ^ 2) := by
      intro v
      have h : 0 ≤ ‖v‖ ^ 2 * (‖v‖ - q) ^ 2 := by positivity
      have : ‖v‖ ^ 3 * (2 * q) ≤ ‖v‖ ^ 4 + q ^ 2 * ‖v‖ ^ 2 := by nlinarith
      have h2 : ‖v‖ ^ 3 ≤ (‖v‖ ^ 4 + q ^ 2 * ‖v‖ ^ 2) / (2 * q) := by
        rw [le_div_iff₀ (by positivity)]; exact this
      calc ‖v‖ ^ 3 ≤ (‖v‖ ^ 4 + q ^ 2 * ‖v‖ ^ 2) / (2 * q) := h2
        _ = (1 / 2) * (‖v‖ ^ 4 * q⁻¹ + q * ‖v‖ ^ 2) := by field_simp
    have h4 : Integrable (fun v : F => ‖v‖ ^ 4) γ := gm_int_norm_pow 4 (by norm_num)
    have h2 : Integrable (fun v : F => ‖v‖ ^ 2) γ := gm_int_norm_pow 2 (by norm_num)
    have hI3 : ∫ v, ‖v‖ ^ 3 ∂γ ≤ (1 / 2) * (n * (n + 2) * q⁻¹ + q * n) := by
      calc ∫ v, ‖v‖ ^ 3 ∂γ ≤ ∫ v, (1 / 2) * (‖v‖ ^ 4 * q⁻¹ + q * ‖v‖ ^ 2) ∂γ :=
            integral_mono hcub (((h4.mul_const q⁻¹).add (h2.const_mul q)).const_mul _) hpt
        _ = (1 / 2) * (n * (n + 2) * q⁻¹ + q * n) := by
            rw [integral_const_mul, integral_add (h4.mul_const _) (h2.const_mul _),
              integral_mul_const, integral_const_mul, gm_m2, gm_m1]
    calc ‖∫ v, ε v • v ∂γ‖ ≤ ∫ v, ‖ε v • v‖ ∂γ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, a * ‖v‖ ^ 3 ∂γ := by
          refine integral_mono herr_int.norm (hcub.const_mul a) fun v => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |ε v| * ‖v‖ ≤ (a * ‖v‖ ^ 2) * ‖v‖ :=
                mul_le_mul_of_nonneg_right (hεb v) (norm_nonneg _)
            _ = a * ‖v‖ ^ 3 := by ring
      _ = a * ∫ v, ‖v‖ ^ 3 ∂γ := integral_const_mul _ _
      _ ≤ a * ((1 / 2) * (n * (n + 2) * q⁻¹ + q * n)) := mul_le_mul_of_nonneg_left hI3 ha
      _ ≤ a * q ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ ha
          have hqi : q⁻¹ = q / q ^ 2 := by field_simp
          have hnd : n * (n + 2) ≤ d * (d + 2) := by nlinarith
          have : (1 / 2) * (n * (n + 2) * q⁻¹ + q * n) ≤ (1 / 2) * (d * (d + 2) * q⁻¹ + q * d) := by
            have hqi0 : 0 ≤ q⁻¹ := inv_nonneg.mpr hq0.le
            have := mul_le_mul_of_nonneg_right hnd hqi0
            nlinarith [mul_le_mul_of_nonneg_left hd hq0.le]
          refine this.trans ?_
          have hq3 : q ^ 3 = q * (d + 3) := by rw [pow_succ, hqq]; ring
          have : d * (d + 2) * q⁻¹ = d * (d + 2) * q / (d + 3) := by
            rw [← hqq]; field_simp
          rw [this, hq3]
          have h5 : d * (d + 2) * q / (d + 3) ≤ q * (d + 2) := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [mul_nonneg hq0.le hd0, hq0]
          nlinarith [hq0, mul_nonneg hq0.le hd0]
      _ = a * (d + 3) ^ ((3 : ℝ) / 2) := by
          congr 1
          rw [hq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          norm_num
  · have h6 : Integrable (fun v : F => ‖v‖ ^ 6) γ := gm_int_norm_pow 6 (by norm_num)
    have hB : Integrable (fun v : F => 2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) γ :=
      ((gm_int_inner_sq g 2).const_mul 2).add (h6.const_mul _)
    have hpt : ∀ v : F, ‖(⟪g, v⟫ + ε v) • v‖ ^ 2 ≤
        2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6 := by
      intro v
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h1 : ε v ^ 2 ≤ a ^ 2 * ‖v‖ ^ 4 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (hεb v) 2
        rw [sq_abs] at this
        calc ε v ^ 2 ≤ (a * ‖v‖ ^ 2) ^ 2 := this
          _ = a ^ 2 * ‖v‖ ^ 4 := by ring
      have h2 : (⟪g, v⟫ + ε v) ^ 2 ≤ 2 * ⟪g, v⟫ ^ 2 + 2 * ε v ^ 2 := by
        nlinarith [sq_nonneg (⟪g, v⟫ - ε v)]
      have h3 : 0 ≤ ‖v‖ ^ 2 := by positivity
      calc (⟪g, v⟫ + ε v) ^ 2 * ‖v‖ ^ 2 ≤ (2 * ⟪g, v⟫ ^ 2 + 2 * ε v ^ 2) * ‖v‖ ^ 2 :=
            mul_le_mul_of_nonneg_right h2 h3
        _ ≤ (2 * ⟪g, v⟫ ^ 2 + 2 * (a ^ 2 * ‖v‖ ^ 4)) * ‖v‖ ^ 2 := by
            gcongr
        _ = 2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6 := by ring
    have hBint : ∫ v, (2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) ∂γ
        ≤ 2 * a ^ 2 * (d + 6) ^ 3 + 2 * (d + 4) * ‖g‖ ^ 2 := by
      rw [integral_add ((gm_int_inner_sq g 2).const_mul 2) (h6.const_mul _), integral_const_mul,
        integral_const_mul, gm_m3]
      have hmg := gm_mg (F := F) g
      have h3 : n * ((n + 2) * (n + 4)) ≤ (d + 6) ^ 3 := by
        have : n * ((n + 2) * (n + 4)) ≤ d * ((d + 2) * (d + 4)) := by
          have h0 : 0 ≤ n + 2 := by linarith
          have h1 : n * (n + 2) ≤ d * (d + 2) := by nlinarith
          nlinarith [mul_nonneg hn0 h0]
        nlinarith [sq_nonneg d]
      have h4 : ((n + 4) * ‖g‖ ^ 2) ≤ (d + 4) * ‖g‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h5 : 2 * a ^ 2 * (n * ((n + 2) * (n + 4))) ≤ 2 * a ^ 2 * (d + 6) ^ 3 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    calc ∫⁻ v, ENNReal.ofReal (‖(⟪g, v⟫ + ε v) • v‖ ^ 2) ∂γ
        ≤ ∫⁻ v, ENNReal.ofReal (2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) ∂γ :=
          lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hpt v)
      _ = ENNReal.ofReal (∫ v, (2 * (⟪g, v⟫ ^ 2 * ‖v‖ ^ 2) + 2 * a ^ 2 * ‖v‖ ^ 6) ∂γ) := by
          rw [ofReal_integral_eq_lintegral_ofReal hB
            (Filter.Eventually.of_forall fun v => by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hBint

end gen

end ZMom

open ZMom ZORiem.RGD

theorem push_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (T : Submodule ℝ E) :
    (stdGaussian E).map (fun u => (T.orthogonalProjection u : T)) = stdGaussian T := by
  have hP : Continuous (fun u : E => (T.orthogonalProjection u : T)) :=
    T.orthogonalProjection.continuous
  apply Measure.ext_of_charFunDual
  ext L
  have hmap : (stdGaussian E).map (fun u => (T.orthogonalProjection u : T))
      = (stdGaussian E).map (⇑T.orthogonalProjection) := rfl
  rw [hmap, charFunDual_map, charFunDual_stdGaussian, charFunDual_stdGaussian]
  have h1 : ‖L.comp T.orthogonalProjection‖ ≤ ‖L‖ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have := T.orthogonalProjection_norm_le
    nlinarith [norm_nonneg L, norm_nonneg T.orthogonalProjection]
  have h2 : ‖L‖ ≤ ‖L.comp T.orthogonalProjection‖ := by
    have hL : L = (L.comp T.orthogonalProjection).comp T.subtypeL := by
      ext t
      simp
    calc ‖L‖ = ‖(L.comp T.orthogonalProjection).comp T.subtypeL‖ := by rw [← hL]
      _ ≤ ‖L.comp T.orthogonalProjection‖ * ‖T.subtypeL‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖L.comp T.orthogonalProjection‖ * 1 :=
          mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le T) (norm_nonneg _)
      _ = _ := mul_one _
  rw [le_antisymm h1 h2]

theorem zo_core {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R)
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hA21 : ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) :
    Integrable (zoGrad M R f mu x) (stdGaussian E) ∧
    ‖∫ u₀, zoGrad M R f mu x u₀ ∂(stdGaussian E) - rgrad M f x‖ ≤
      (mu * L / 2) * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2) ∧
    ∫⁻ u₀, ENNReal.ofReal (‖zoGrad M R f mu x u₀‖ ^ 2) ∂(stdGaussian E) ≤
      ENNReal.ofReal (2 * (mu * L / 2) ^ 2 * ((d : ℝ) + 6) ^ 3 + 2 * ((d : ℝ) + 4) * ‖rgrad M f x‖ ^ 2) ∧
    Continuous (zoGrad M R f mu x) := by
  classical
  set T := tangentSpace M x with hT
  have hdim : (Module.finrank ℝ T : ℝ) ≤ d := by
    exact_mod_cast tangent_finrank_le M d hM x hx
  have hrg : rgrad M f x ∈ T := by
    unfold ZORiem.RGD.rgrad
    exact Submodule.starProjection_apply_mem _ _
  let g : T := ⟨rgrad M f x, hrg⟩
  have hgn : ‖g‖ = ‖rgrad M f x‖ := rfl
  have hRx := (hR x hx).2.2.1
  have hRc : Continuous (fun η : T => R x η) := hRx.continuous
  let ε : T → ℝ := fun v =>
    (f (R x (mu • (v : E))) - f x - mu * ⟪rgrad M f x, (v : E)⟫_ℝ) / mu
  have hεc : Continuous ε := by
    have h1 : Continuous (fun v : T => R x (mu • (v : E))) := by
      have : Continuous (fun v : T => (mu • v : T)) := continuous_const_smul mu
      exact hRc.comp this
    have := hf.continuous
    show Continuous fun v : T => (f (R x (mu • (v : E))) - f x - mu * ⟪rgrad M f x, (v : E)⟫_ℝ) / mu
    refine Continuous.div_const ?_ _
    exact ((this.comp h1).sub continuous_const).sub
      (continuous_const.mul (by fun_prop))
  have hεb : ∀ v : T, |ε v| ≤ (mu * L / 2) * ‖v‖ ^ 2 := by
    intro v
    have h := hA21 x hx (mu • (v : E)) (T.smul_mem mu v.2)
    rw [inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
    show |(f (R x (mu • (v : E))) - f x - mu * ⟪rgrad M f x, (v : E)⟫_ℝ) / mu| ≤ _
    rw [abs_div, abs_of_pos hmu, div_le_iff₀ hmu]
    calc _ ≤ L / 2 * (mu ^ 2 * ‖(v : E)‖ ^ 2) := h
      _ = _ := by simp only [Submodule.coe_norm]; ring
  have hA := gm_abstract (F := T) g (mu * L / 2) (by positivity) ε hεc hεb (d : ℝ) hdim
  obtain ⟨hAint, hAbias, hAsq⟩ := hA
  -- G and the representation of zoGrad
  let G : T → T := fun v => (⟪g, v⟫ + ε v) • v
  have hGc : Continuous G := by
    have : Continuous fun v : T => ⟪g, v⟫ := by fun_prop
    exact (this.add hεc).smul continuous_id
  have hzo : ∀ u₀ : E, zoGrad M R f mu x u₀ = T.subtypeL (G (T.orthogonalProjection u₀)) := by
    intro u₀
    have hdir : ZORiem.RGD.dir M x u₀ = ((T.orthogonalProjection u₀ : T) : E) := rfl
    simp only [ZORiem.RGD.zoGrad, hdir]
    simp only [G, ε, Submodule.subtypeL_apply, Submodule.coe_smul]
    congr 1
    have : ⟪g, T.orthogonalProjection u₀⟫ = ⟪rgrad M f x, ((T.orthogonalProjection u₀ : T) : E)⟫_ℝ := rfl
    rw [this]
    field_simp
    ring
  have hPm : Measurable (fun u : E => (T.orthogonalProjection u : T)) :=
    T.orthogonalProjection.continuous.measurable
  have hmap := push_proj T
  have hZ : zoGrad M R f mu x = fun u₀ => T.subtypeL (G (T.orthogonalProjection u₀)) :=
    funext hzo
  have hGP : Integrable (fun u₀ : E => G (T.orthogonalProjection u₀)) (stdGaussian E) := by
    have h1 : Integrable G ((stdGaussian E).map (fun u => (T.orthogonalProjection u : T))) := by
      rw [hmap]; exact hAint
    exact (integrable_map_measure hGc.aestronglyMeasurable hPm.aemeasurable).mp h1
  have hint : ∫ u₀, G (T.orthogonalProjection u₀) ∂(stdGaussian E) = ∫ v, G v ∂(stdGaussian T) := by
    rw [← hmap, integral_map hPm.aemeasurable hGc.aestronglyMeasurable]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hZ]
    exact T.subtypeL.integrable_comp hGP
  · rw [hZ]
    simp only
    rw [ContinuousLinearMap.integral_comp_comm _ hGP, hint]
    have : rgrad M f x = T.subtypeL g := rfl
    rw [this, ← map_sub]
    simp only [Submodule.subtypeL_apply, Submodule.coe_norm]
    exact hAbias
  · have h1 : ∀ u₀ : E, ‖zoGrad M R f mu x u₀‖ = ‖G (T.orthogonalProjection u₀)‖ := by
      intro u₀; rw [hzo]; simp
    simp_rw [h1]
    have hmeas : Measurable (fun v : T => ENNReal.ofReal (‖G v‖ ^ 2)) := by fun_prop
    have : ∫⁻ u₀, ENNReal.ofReal (‖G (T.orthogonalProjection u₀)‖ ^ 2) ∂(stdGaussian E)
        = ∫⁻ v, ENNReal.ofReal (‖G v‖ ^ 2) ∂(stdGaussian T) := by
      rw [← hmap, lintegral_map hmeas hPm]
    rw [this]
    have h := hAsq
    rw [hgn] at h
    exact h
  · rw [hZ]
    exact T.subtypeL.continuous.comp (hGc.comp T.orthogonalProjection.continuous)


section batch

lemma real_batch {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 1 ≤ m)
    (φ : S → ℝ) (hφ : Measurable φ) (h2 : Integrable (fun p => φ p ^ 2) ν) (t : ℝ) :
    Integrable (fun s : Fin m → S => (((1 / (m:ℝ)) * ∑ i, φ (s i)) - t) ^ 2)
        (Measure.pi fun _ => ν) ∧
    ∫ s : Fin m → S, (((1 / (m:ℝ)) * ∑ i, φ (s i)) - t) ^ 2 ∂(Measure.pi fun _ => ν)
      ≤ (∫ p, φ p ^ 2 ∂ν) / m + ((∫ p, φ p ∂ν) - t) ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmem : MemLp φ 2 ν := (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2 h2
  set π : Measure (Fin m → S) := Measure.pi fun _ => ν with hπ
  set a := ∫ p, φ p ∂ν with ha
  have hmemG : MemLp (∑ i : Fin m, fun ω : Fin m → S => φ (ω i)) 2 π := by
    refine memLp_finsetSum' _ (fun i _ => ?_)
    exact hmem.comp_measurePreserving (measurePreserving_eval _ i)
  set G : (Fin m → S) → ℝ := fun s => ∑ i, φ (s i) with hG
  have hGe : (∑ i : Fin m, fun ω : Fin m → S => φ (ω i)) = G := by
    funext s; simp [hG]
  rw [hGe] at hmemG
  have hGint : Integrable G π := hmemG.integrable (by norm_num)
  have hG2 : Integrable (fun s => G s ^ 2) π := hmemG.integrable_sq
  have hmeanG : ∫ s, G s ∂π = m * a := by
    simp only [hG]
    rw [integral_finsetSum]
    · have : ∀ i : Fin m, ∫ s : Fin m → S, φ (s i) ∂π = a := fun i =>
        integral_comp_eval (μ := fun _ : Fin m => ν) hφ.aestronglyMeasurable
      simp [this]
    · intro i _
      have hI : Integrable φ ν := hmem.integrable (by norm_num)
      exact (measurePreserving_eval (fun _ : Fin m => ν) i).integrable_comp_of_integrable hI
  have hvarG : Var[G; π] = m * Var[φ; ν] := by
    have := variance_sum_pi (μ := fun _ : Fin m => ν) (X := fun _ => φ) (fun _ => hmem)
    rw [hGe.symm] at *
    rw [hGe] at this
    simpa using this
  have hvar_le : Var[φ; ν] ≤ ∫ p, φ p ^ 2 ∂ν := by
    have := variance_le_expectation_sq (μ := ν) hφ.aestronglyMeasurable
    simpa using this
  have hvd : Var[G; π] = ∫ s, G s ^ 2 ∂π - (m * a) ^ 2 := by
    rw [variance_eq_sub hmemG, ← hmeanG]
    simp
  have hexp : ∀ s, (((1 / (m:ℝ)) * G s) - t) ^ 2
      = (1 / (m:ℝ)) ^ 2 * G s ^ 2 - (2 * t / m) * G s + t ^ 2 := by
    intro s; field_simp; ring
  have hint : Integrable (fun s => (((1 / (m:ℝ)) * G s) - t) ^ 2) π := by
    simp_rw [hexp]
    exact ((hG2.const_mul _).sub (hGint.const_mul _)).add (integrable_const _)
  refine ⟨hint, ?_⟩
  show ∫ s, (((1 / (m:ℝ)) * G s) - t) ^ 2 ∂π ≤ _
  simp_rw [hexp]
  have hI1 : Integrable (fun s => (1 / (m:ℝ)) ^ 2 * G s ^ 2) π := hG2.const_mul _
  have hI2 : Integrable (fun s => 2 * t / m * G s) π := hGint.const_mul _
  have hI3 : Integrable (fun s => (1 / (m:ℝ)) ^ 2 * G s ^ 2 - 2 * t / m * G s) π := hI1.sub hI2
  have e1 : ∫ s, ((1 / (m:ℝ)) ^ 2 * G s ^ 2 - 2 * t / m * G s + t ^ 2) ∂π
      = (1 / (m:ℝ)) ^ 2 * ∫ s, G s ^ 2 ∂π - 2 * t / m * (m * a) + t ^ 2 := by
    rw [integral_add hI3 (integrable_const _), integral_sub hI1 hI2, integral_const_mul,
      integral_const_mul, hmeanG]
    simp
  rw [e1]
  have h1 : ∫ s, G s ^ 2 ∂π = m * Var[φ; ν] + (m * a) ^ 2 := by linarith
  rw [h1]
  have h3 : (1 / (m:ℝ)) ^ 2 * (m * Var[φ; ν] + (m * a) ^ 2) - 2 * t / m * (m * a) + t ^ 2
      = Var[φ; ν] / m + (a - t) ^ 2 := by
    field_simp; ring
  rw [h3]
  have : Var[φ; ν] / m ≤ (∫ p, φ p ^ 2 ∂ν) / m := by gcongr
  linarith


lemma vec_batch {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {S : Type*} [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
    (m : ℕ) (hm : 1 ≤ m) (Z : S → E) (hZ : Measurable Z)
    (h2 : Integrable (fun p => ‖Z p‖ ^ 2) ν) (g₀ : E) :
    Integrable (fun s : Fin m → S => ‖(1 / (m:ℝ)) • ∑ i, Z (s i) - g₀‖ ^ 2)
        (Measure.pi fun _ => ν) ∧
    ∫ s : Fin m → S, ‖(1 / (m:ℝ)) • ∑ i, Z (s i) - g₀‖ ^ 2 ∂(Measure.pi fun _ => ν)
      ≤ (∫ p, ‖Z p‖ ^ 2 ∂ν) / m + ‖(∫ p, Z p ∂ν) - g₀‖ ^ 2 := by
  classical
  set b := stdOrthonormalBasis ℝ E with hb
  have hZ1 : Integrable Z ν := by
    have hmem : MemLp Z 2 ν := by
      exact (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).2 h2
    exact hmem.integrable (by norm_num)
  have hφ : ∀ k, Measurable (fun p => ⟪b k, Z p⟫_ℝ) := fun k => by fun_prop
  have hφ2 : ∀ k, Integrable (fun p => (⟪b k, Z p⟫_ℝ) ^ 2) ν := by
    intro k
    refine h2.mono' (by fun_prop : Measurable fun p => (⟪b k, Z p⟫_ℝ) ^ 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := abs_real_inner_le_norm (b k) (Z p)
    rw [b.norm_eq_one k, one_mul] at this
    have h3 : (⟪b k, Z p⟫_ℝ) ^ 2 ≤ ‖Z p‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact h3
  set t : Fin (Module.finrank ℝ E) → ℝ := fun k => ⟪b k, g₀⟫_ℝ with ht
  have hcoord : ∀ s : Fin m → S, ‖(1 / (m:ℝ)) • ∑ i, Z (s i) - g₀‖ ^ 2
      = ∑ k, (((1 / (m:ℝ)) * ∑ i, ⟪b k, Z (s i)⟫_ℝ) - t k) ^ 2 := by
    intro s
    rw [← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sub_right, inner_smul_right, inner_sum]
  have hR := fun k => real_batch ν m hm (fun p => ⟪b k, Z p⟫_ℝ) (hφ k) (hφ2 k) (t k)
  simp_rw [hcoord]
  refine ⟨integrable_finsetSum _ (fun k _ => (hR k).1), ?_⟩
  rw [integral_finsetSum _ (fun k _ => (hR k).1)]
  refine (Finset.sum_le_sum fun k _ => (hR k).2).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_div]
  have e1 : ∑ k, ∫ p, (⟪b k, Z p⟫_ℝ) ^ 2 ∂ν = ∫ p, ‖Z p‖ ^ 2 ∂ν := by
    rw [← integral_finsetSum _ (fun k _ => hφ2 k)]
    congr 1; funext p; exact b.sum_sq_inner_right (Z p)
  have e2 : ∑ k, ((∫ p, ⟪b k, Z p⟫_ℝ ∂ν) - t k) ^ 2 = ‖(∫ p, Z p ∂ν) - g₀‖ ^ 2 := by
    rw [← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sub_right, integral_inner hZ1]
  rw [e1, e2]
end batch

open ZORiem.RGD ZORiem.RSGD

theorem lemma31 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : ZORiem.RGD.IsRetraction M R)
    {Ξ : Type*} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    (F : E → Ξ → ℝ) (hFmeas : Measurable (Function.uncurry F))
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 ≤ L)
    (hF21 : ∀ᵐ ξ ∂Pξ, Differentiable ℝ (fun y => F y ξ) ∧
      ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
        |F (R x η) ξ - F x ξ - ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (σ : ℝ)
    (hA23 : ∀ x ∈ M,
      Integrable (fun ξ => F x ξ) Pξ ∧ ∫ ξ, F x ξ ∂Pξ = f x ∧
      Integrable (fun ξ => ZORiem.RGD.rgrad M (fun y => F y ξ) x) Pξ ∧
      ∫ ξ, ZORiem.RGD.rgrad M (fun y => F y ξ) x ∂Pξ = ZORiem.RGD.rgrad M f x ∧
      ∫⁻ ξ, ENNReal.ofReal (‖ZORiem.RGD.rgrad M (fun y => F y ξ) x - ZORiem.RGD.rgrad M f x‖ ^ 2) ∂Pξ ≤
        ENNReal.ofReal (σ ^ 2))
    (x : E) (hx : x ∈ M) (mu : ℝ) (hmu : 0 < mu) (m : ℕ) (hm : 1 ≤ m) :
    ∫⁻ s, ENNReal.ofReal (‖zoGradBatch M R F mu m x s - ZORiem.RGD.rgrad M f x‖ ^ 2) ∂(batchLaw E Pξ m) ≤
      ENNReal.ofReal (mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 + 8 * ((d : ℝ) + 4) / m * σ ^ 2 +
        8 * ((d : ℝ) + 4) / m * ‖ZORiem.RGD.rgrad M f x‖ ^ 2) := by
  classical
  obtain ⟨-, -, hrint, hrmean, hsig⟩ := hA23 x hx
  set γ := stdGaussian E with hγ
  set ν : Measure (E × Ξ) := γ.prod Pξ with hν
  haveI : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  set g₀ := ZORiem.RGD.rgrad M f x with hg₀
  set r : Ξ → E := fun ξ => ZORiem.RGD.rgrad M (fun y => F y ξ) x with hr
  set Z : E × Ξ → E := fun p => zoGrad M R (fun y => F y p.2) mu x p.1 with hZdef
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hm0 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  -- measurability of Z
  set T := tangentSpace M x with hT
  have hRc : Continuous (fun η : T => R x η) := (hR x hx).2.2.1.continuous
  have hRcont : Continuous (fun u : E => R x (mu • dir M x u)) := by
    have h1 : Continuous (fun v : T => R x (mu • (v : E))) := by
      have : Continuous (fun v : T => (mu • v : T)) := continuous_const_smul mu
      exact hRc.comp this
    exact h1.comp T.orthogonalProjection.continuous
  have hdirc : Continuous (fun u : E => dir M x u) := by
    have : (fun u : E => dir M x u) = fun u => ((T.orthogonalProjection u : T) : E) := rfl
    rw [this]
    exact continuous_subtype_val.comp T.orthogonalProjection.continuous
  have hZm : Measurable Z := by
    have h1 : Measurable (fun p : E × Ξ => F (R x (mu • dir M x p.1)) p.2) :=
      hFmeas.comp ((hRcont.measurable.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable (fun p : E × Ξ => F x p.2) :=
      hFmeas.comp (measurable_const.prodMk measurable_snd)
    exact (((h1.sub h2).div_const mu)).smul (hdirc.measurable.comp measurable_fst)
  -- constants
  set B : ℝ := (mu * L / 2) * ((d : ℝ) + 3) ^ ((3 : ℝ) / 2) with hB
  set K : ℝ := 2 * (mu * L / 2) ^ 2 * ((d : ℝ) + 6) ^ 3 with hK
  -- per-ξ facts
  have hgood : ∀ᵐ ξ ∂Pξ,
      ‖(∫ u, Z (u, ξ) ∂γ) - r ξ‖ ≤ B ∧
      ∫⁻ u, ENNReal.ofReal (‖Z (u, ξ)‖ ^ 2) ∂γ ≤
        ENNReal.ofReal (K + 2 * ((d : ℝ) + 4) * ‖r ξ‖ ^ 2) := by
    filter_upwards [hF21] with ξ hξ
    obtain ⟨hdiff, hA⟩ := hξ
    obtain ⟨-, hbias, hsq, -⟩ := zo_core M d hM R hR (fun y => F y ξ) hdiff L hL hA x hx mu hmu
    exact ⟨hbias, hsq⟩
  -- second moment of Z
  have hQ : ∫⁻ p, ENNReal.ofReal (‖Z p‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (K + 4 * ((d : ℝ) + 4) * σ ^ 2 + 4 * ((d : ℝ) + 4) * ‖g₀‖ ^ 2) := by
    have hmeasf : Measurable (fun p : E × Ξ => ENNReal.ofReal (‖Z p‖ ^ 2)) := by
      have : Measurable (fun p : E × Ξ => ‖Z p‖) := hZm.norm
      fun_prop
    rw [hν, lintegral_prod_symm _ hmeasf.aemeasurable]
    have hd4 : (0 : ℝ) ≤ 4 * ((d : ℝ) + 4) := by positivity
    calc ∫⁻ ξ, ∫⁻ u, ENNReal.ofReal (‖Z (u, ξ)‖ ^ 2) ∂γ ∂Pξ
        ≤ ∫⁻ ξ, (ENNReal.ofReal (K + 4 * ((d : ℝ) + 4) * ‖g₀‖ ^ 2)
            + ENNReal.ofReal (4 * ((d : ℝ) + 4)) * ENNReal.ofReal (‖r ξ - g₀‖ ^ 2)) ∂Pξ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hgood] with ξ hξ
          refine hξ.2.trans ?_
          rw [← ENNReal.ofReal_mul hd4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hh : ‖r ξ‖ ≤ ‖r ξ - g₀‖ + ‖g₀‖ := by
            have := norm_add_le (r ξ - g₀) g₀
            simpa using this
          have : ‖r ξ‖ ^ 2 ≤ 2 * ‖r ξ - g₀‖ ^ 2 + 2 * ‖g₀‖ ^ 2 := by
            nlinarith [sq_nonneg (‖r ξ - g₀‖ - ‖g₀‖), norm_nonneg (r ξ - g₀), norm_nonneg g₀,
              norm_nonneg (r ξ)]
          nlinarith [this]
      _ = ENNReal.ofReal (K + 4 * ((d : ℝ) + 4) * ‖g₀‖ ^ 2)
            + ENNReal.ofReal (4 * ((d : ℝ) + 4)) *
              ∫⁻ ξ, ENNReal.ofReal (‖r ξ - g₀‖ ^ 2) ∂Pξ := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (K + 4 * ((d : ℝ) + 4) * ‖g₀‖ ^ 2)
            + ENNReal.ofReal (4 * ((d : ℝ) + 4)) * ENNReal.ofReal (σ ^ 2) := by
          gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul hd4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hZ2int : Integrable (fun p => ‖Z p‖ ^ 2) ν := by
    refine ⟨(hZm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p => by positivity)]
    exact lt_of_le_of_lt hQ ENNReal.ofReal_lt_top
  have hQreal : ∫ p, ‖Z p‖ ^ 2 ∂ν ≤ K + 4 * ((d : ℝ) + 4) * σ ^ 2 + 4 * ((d : ℝ) + 4) * ‖g₀‖ ^ 2 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hZ2int
      (Filter.Eventually.of_forall fun p => by positivity)
    rw [← h1] at hQ
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hQ
  have hZ1 : Integrable Z ν :=
    ((memLp_two_iff_integrable_sq_norm hZm.aestronglyMeasurable).2 hZ2int).integrable (by norm_num)
  have he : Integrable (fun ξ => ∫ u, Z (u, ξ) ∂γ) Pξ := hZ1.integral_prod_right
  have hc : ∫ p, Z p ∂ν = ∫ ξ, (∫ u, Z (u, ξ) ∂γ) ∂Pξ := by
    rw [hν]; exact integral_prod_symm _ hZ1
  have hcb : ‖(∫ p, Z p ∂ν) - g₀‖ ≤ B := by
    have h1 : (∫ p, Z p ∂ν) - g₀ = ∫ ξ, ((∫ u, Z (u, ξ) ∂γ) - r ξ) ∂Pξ := by
      rw [hc, integral_sub he hrint]
      simp only [hr]
      rw [hrmean]
    rw [h1]
    have := norm_integral_le_of_norm_le_const (μ := Pξ)
      (f := fun ξ => (∫ u, Z (u, ξ) ∂γ) - r ξ) (C := B)
      (by filter_upwards [hgood] with ξ hξ using hξ.1)
    simpa using this
  obtain ⟨hint, hle⟩ := vec_batch ν m hm Z hZm hZ2int g₀
  have hbat : ∀ s : Fin m → E × Ξ, zoGradBatch M R F mu m x s = (1 / (m:ℝ)) • ∑ i, Z (s i) :=
    fun s => rfl
  simp_rw [hbat]
  show ∫⁻ s, ENNReal.ofReal (‖(1 / (m:ℝ)) • ∑ i, Z (s i) - g₀‖ ^ 2) ∂(Measure.pi fun _ => ν) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun s => by positivity)]
  refine ENNReal.ofReal_le_ofReal (hle.trans ?_)
  have hB2 : ‖(∫ p, Z p ∂ν) - g₀‖ ^ 2 ≤ (mu * L / 2) ^ 2 * ((d : ℝ) + 6) ^ 3 / 1 := by
    have hsq' : (((d : ℝ) + 3) ^ ((3 : ℝ) / 2)) ^ 2 = ((d : ℝ) + 3) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      norm_num
    calc ‖(∫ p, Z p ∂ν) - g₀‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcb 2
      _ = (mu * L / 2) ^ 2 * ((d : ℝ) + 3) ^ 3 := by rw [hB, mul_pow, hsq']
      _ ≤ (mu * L / 2) ^ 2 * ((d : ℝ) + 6) ^ 3 / 1 := by
          rw [div_one]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 3)
            (by positivity)
  have hu : 0 ≤ ((d : ℝ) + 4) / m := by positivity
  have e1 : 8 * ((d : ℝ) + 4) / m = 8 * (((d : ℝ) + 4) / m) := by ring
  have e2 : (K + 4 * ((d : ℝ) + 4) * σ ^ 2 + 4 * ((d : ℝ) + 4) * ‖g₀‖ ^ 2) / m
      = K / m + 4 * (((d : ℝ) + 4) / m) * σ ^ 2 + 4 * (((d : ℝ) + 4) / m) * ‖g₀‖ ^ 2 := by
    ring
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have h3 : K / m ≤ K := div_le_self hK0 hm0
  have hQd : (∫ p, ‖Z p‖ ^ 2 ∂ν) / m ≤ (K + 4 * ((d : ℝ) + 4) * σ ^ 2 +
      4 * ((d : ℝ) + 4) * ‖g₀‖ ^ 2) / m := by gcongr
  have hKB : K + (mu * L / 2) ^ 2 * ((d : ℝ) + 6) ^ 3 / 1 = 3 / 4 * (mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3) := by
    rw [hK]; ring
  have hW : 0 ≤ mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 := by positivity
  rw [e1]
  rw [e2] at hQd
  nlinarith [mul_nonneg hu (sq_nonneg σ), mul_nonneg hu (sq_nonneg ‖g₀‖)]

open ZORiem.RGD ZORiem.RSGD

theorem zo_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (M : Set E) (R : E → E → E) (f : E → ℝ) (mu : ℝ) (x u : E) :
    zoGrad M R f mu x u ∈ tangentSpace M x := by
  simp only [ZORiem.RGD.zoGrad, ZORiem.RGD.dir]
  exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)

theorem zoB_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Ξ : Type*} (M : Set E) (R : E → E → E) (F : E → Ξ → ℝ) (mu : ℝ)
    (m : ℕ) (x : E) (s : Fin m → E × Ξ) :
    zoGradBatch M R F mu m x s ∈ tangentSpace M x := by
  unfold zoGradBatch
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => zo_mem M R _ mu x _)

theorem zoB_measurable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ξ : Type*} [MeasurableSpace Ξ]
    (M : Set E) (R : E → E → E) (hRmeas : Measurable (Function.uncurry R))
    (hPmeas : Measurable (fun x : E => (tangentSpace M x).starProjection))
    (F : E → Ξ → ℝ) (hFmeas : Measurable (Function.uncurry F)) (mu : ℝ) (m : ℕ) :
    Measurable (fun p : E × (Fin m → E × Ξ) => zoGradBatch M R F mu m p.1 p.2) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hP2 : Measurable (fun p : E × E => (tangentSpace M p.1).starProjection p.2) := by
    have : ∀ p : E × E, (tangentSpace M p.1).starProjection p.2
        = ∑ i, ⟪b i, p.2⟫ • (tangentSpace M p.1).starProjection (b i) := by
      intro p
      conv_lhs => rw [← b.sum_repr' p.2]
      simp [map_sum, map_smul]
    simp_rw [this]
    refine Finset.measurable_sum _ fun i _ => ?_
    refine Measurable.smul (by fun_prop) ?_
    exact ((ContinuousLinearMap.apply ℝ E (b i)).continuous.measurable.comp
      (hPmeas.comp measurable_fst))
  have hterm : Measurable (fun p : E × (E × Ξ) =>
      zoGrad M R (fun y => F y p.2.2) mu p.1 p.2.1) := by
    unfold ZORiem.RGD.zoGrad ZORiem.RGD.dir
    have hu : Measurable (fun p : E × (E × Ξ) => (tangentSpace M p.1).starProjection p.2.1) :=
      by
        have hg : Measurable (fun p : E × (E × Ξ) => (p.1, p.2.1)) := by fun_prop
        have := hP2.comp hg
        exact this
    have h1 : Measurable (fun p : E × (E × Ξ) =>
        R p.1 (mu • (tangentSpace M p.1).starProjection p.2.1)) :=
      hRmeas.comp ((measurable_fst (α := E) (β := E × Ξ)).prodMk (hu.const_smul mu))
    have h2 : Measurable (fun p : E × (E × Ξ) =>
        F (R p.1 (mu • (tangentSpace M p.1).starProjection p.2.1)) p.2.2) :=
      hFmeas.comp (h1.prodMk (by fun_prop : Measurable (fun p : E × (E × Ξ) => p.2.2)))
    have h3 : Measurable (fun p : E × (E × Ξ) => F p.1 p.2.2) :=
      hFmeas.comp ((measurable_fst (α := E) (β := E × Ξ)).prodMk
        (by fun_prop : Measurable (fun p : E × (E × Ξ) => p.2.2)))
    exact ((h2.sub h3).div_const mu).smul hu
  unfold zoGradBatch
  refine Measurable.const_smul ?_ _
  refine Finset.measurable_sum _ fun i _ => ?_
  exact hterm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

theorem f_A21 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (R : E → E → E) (hR : IsRetraction M R)
    {Ξ : Type*} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    (F : E → Ξ → ℝ) (f : E → ℝ) (L : ℝ)
    (hF21 : ∀ᵐ ξ ∂Pξ, Differentiable ℝ (fun y => F y ξ) ∧
      ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
        |F (R x η) ξ - F x ξ - ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (σ : ℝ)
    (hA23 : ∀ x ∈ M,
      Integrable (fun ξ => F x ξ) Pξ ∧ ∫ ξ, F x ξ ∂Pξ = f x ∧
      Integrable (fun ξ => ZORiem.RGD.rgrad M (fun y => F y ξ) x) Pξ ∧
      ∫ ξ, ZORiem.RGD.rgrad M (fun y => F y ξ) x ∂Pξ = ZORiem.RGD.rgrad M f x ∧
      ∫⁻ ξ, ENNReal.ofReal (‖ZORiem.RGD.rgrad M (fun y => F y ξ) x - ZORiem.RGD.rgrad M f x‖ ^ 2) ∂Pξ ≤
        ENNReal.ofReal (σ ^ 2)) :
    ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
      |f (R x η) - f x - ⟪ZORiem.RGD.rgrad M f x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2 := by
  intro x hx η hη
  have hRx : R x η ∈ M := (hR x hx).1 η hη
  obtain ⟨hi0, he0, hir, her, -⟩ := hA23 x hx
  obtain ⟨hi1, he1, -⟩ := hA23 (R x η) hRx
  have hip : Integrable (fun ξ => ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ) Pξ := by
    simpa [real_inner_comm] using hir.const_inner η
  have h1 : f (R x η) - f x - ⟪ZORiem.RGD.rgrad M f x, η⟫_ℝ
      = ∫ ξ, (F (R x η) ξ - F x ξ - ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ) ∂Pξ := by
    have h2 : (∫ ξ, ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ ∂Pξ)
        = ⟪ZORiem.RGD.rgrad M f x, η⟫_ℝ := by
      have := integral_inner (𝕜 := ℝ) hir η
      rw [← her, ← real_inner_comm, ← this]
      congr 1; funext ξ; exact real_inner_comm _ _
    have hI3 : Integrable (fun ξ => F (R x η) ξ - F x ξ) Pξ := hi1.sub hi0
    rw [integral_sub hI3 hip, integral_sub hi1 hi0, he0, he1, h2]
  rw [h1]
  have := norm_integral_le_of_norm_le_const (μ := Pξ)
    (f := fun ξ => F (R x η) ξ - F x ξ - ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ)
    (C := L / 2 * ‖η‖ ^ 2)
    (by filter_upwards [hF21] with ξ hξ using by simpa using hξ.2 x hx η hη)
  simpa using this

theorem batch_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : IsRetraction M R)
    {Ξ : Type*} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    (F : E → Ξ → ℝ) (hFmeas : Measurable (Function.uncurry F))
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 < L)
    (hF21 : ∀ᵐ ξ ∂Pξ, Differentiable ℝ (fun y => F y ξ) ∧
      ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
        |F (R x η) ξ - F x ξ - ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (σ : ℝ)
    (hA23 : ∀ x ∈ M,
      Integrable (fun ξ => F x ξ) Pξ ∧ ∫ ξ, F x ξ ∂Pξ = f x ∧
      Integrable (fun ξ => ZORiem.RGD.rgrad M (fun y => F y ξ) x) Pξ ∧
      ∫ ξ, ZORiem.RGD.rgrad M (fun y => F y ξ) x ∂Pξ = ZORiem.RGD.rgrad M f x ∧
      ∫⁻ ξ, ENNReal.ofReal (‖ZORiem.RGD.rgrad M (fun y => F y ξ) x - ZORiem.RGD.rgrad M f x‖ ^ 2) ∂Pξ ≤
        ENNReal.ofReal (σ ^ 2))
    (xstar : E) (hmin : ∀ y ∈ M, f xstar ≤ f y)
    (mu : ℝ) (hmu : 0 < mu) (m : ℕ) (hm : 16 * (d + 4) ≤ m) (η : ℝ) (hη : η = 1 / L)
    (x : E) (hx : x ∈ M) :
    ∫⁻ s, ENNReal.ofReal (f (R x (-η • zoGradBatch M R F mu m x s)) - f xstar) ∂(batchLaw E Pξ m)
      + ENNReal.ofReal (η / 4 * ‖rgrad M f x‖ ^ 2)
      ≤ ENNReal.ofReal (f x - f xstar + η / 2 * (mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 +
          8 * ((d : ℝ) + 4) / m * σ ^ 2)) := by
  classical
  have hA21 := f_A21 M R hR Pξ F f L hF21 σ hA23
  have hm1 : 1 ≤ m := le_trans (by omega) hm
  have hl := lemma31 M d hM R hR Pξ F hFmeas f hf L hL.le hF21 σ hA23 x hx mu hmu m hm1
  set π := batchLaw E Pξ m with hπ
  set g := rgrad M f x with hg
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηL : L / 2 * η ^ 2 = η / 2 := by rw [hη]; field_simp
  have hmR : (16 : ℝ) * ((d : ℝ) + 4) ≤ m := by exact_mod_cast hm
  have hcm : 8 * ((d : ℝ) + 4) / m ≤ 1 / 2 := by
    rw [div_le_iff₀ hm0]; linarith
  set V : ℝ := mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 + 8 * ((d : ℝ) + 4) / m * σ ^ 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  have hRM : ∀ s, R x (-η • zoGradBatch M R F mu m x s) ∈ M := fun s =>
    (hR x hx).1 _ ((tangentSpace M x).smul_mem _ (zoB_mem M R F mu m x s))
  have hpt : ∀ s, ENNReal.ofReal (f (R x (-η • zoGradBatch M R F mu m x s)) - f xstar)
      + ENNReal.ofReal (η / 2 * ‖g‖ ^ 2)
      ≤ ENNReal.ofReal (f x - f xstar) + ENNReal.ofReal (η / 2) *
        ENNReal.ofReal (‖zoGradBatch M R F mu m x s - g‖ ^ 2) := by
    intro s
    set gb := zoGradBatch M R F mu m x s with hgb
    have h := hA21 x hx (-η • gb) ((tangentSpace M x).smul_mem _ (zoB_mem M R F mu m x s))
    have hn : ‖-η • gb‖ ^ 2 = η ^ 2 * ‖gb‖ ^ 2 := by
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hη0]; ring
    rw [inner_smul_right, hn] at h
    have h' := (abs_le.mp h).2
    have hnorm : ‖gb - g‖ ^ 2 = ‖gb‖ ^ 2 - 2 * ⟪gb, g⟫_ℝ + ‖g‖ ^ 2 := norm_sub_sq_real gb g
    have hcomm : ⟪g, gb⟫_ℝ = ⟪gb, g⟫_ℝ := real_inner_comm _ _
    have hfs := hmin _ (hRM s)
    have hfx : 0 ≤ f x - f xstar := by linarith [hmin x hx]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hfx (by positivity),
      ← ENNReal.ofReal_add (by linarith) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : L / 2 * (η ^ 2 * ‖gb‖ ^ 2) = η / 2 * ‖gb‖ ^ 2 := by rw [← mul_assoc, hηL]
    nlinarith [h', h4, hnorm, hcomm]
  have hc4 : ENNReal.ofReal (η / 2 * ‖g‖ ^ 2) =
      ENNReal.ofReal (η / 4 * ‖g‖ ^ 2) + ENNReal.ofReal (η / 4 * ‖g‖ ^ 2) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hfx : 0 ≤ f x - f xstar := by linarith [hmin x hx]
  have hint : ∫⁻ s, ENNReal.ofReal (f (R x (-η • zoGradBatch M R F mu m x s)) - f xstar) ∂π
      + ENNReal.ofReal (η / 2 * ‖g‖ ^ 2)
      ≤ ENNReal.ofReal (f x - f xstar) + ENNReal.ofReal (η / 2) *
        ENNReal.ofReal (V + 8 * ((d : ℝ) + 4) / m * ‖g‖ ^ 2) := by
    calc _ = ∫⁻ s, (ENNReal.ofReal (f (R x (-η • zoGradBatch M R F mu m x s)) - f xstar)
            + ENNReal.ofReal (η / 2 * ‖g‖ ^ 2)) ∂π := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ s, (ENNReal.ofReal (f x - f xstar) + ENNReal.ofReal (η / 2) *
            ENNReal.ofReal (‖zoGradBatch M R F mu m x s - g‖ ^ 2)) ∂π := lintegral_mono hpt
      _ = ENNReal.ofReal (f x - f xstar) + ENNReal.ofReal (η / 2) *
            ∫⁻ s, ENNReal.ofReal (‖zoGradBatch M R F mu m x s - g‖ ^ 2) ∂π := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := by
          gcongr
  have hW : ENNReal.ofReal (f x - f xstar) + ENNReal.ofReal (η / 2) *
        ENNReal.ofReal (V + 8 * ((d : ℝ) + 4) / m * ‖g‖ ^ 2)
      ≤ ENNReal.ofReal (f x - f xstar + η / 2 * V) + ENNReal.ofReal (η / 4 * ‖g‖ ^ 2) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hfx (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 8 * ((d : ℝ) + 4) / m * ‖g‖ ^ 2 ≤ 1 / 2 * ‖g‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hcm (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hη0.le]
  have hfin : ENNReal.ofReal (η / 4 * ‖g‖ ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (ENNReal.add_le_add_iff_right hfin).1 ?_
  calc _ = ∫⁻ s, ENNReal.ofReal (f (R x (-η • zoGradBatch M R F mu m x s)) - f xstar) ∂π
        + ENNReal.ofReal (η / 2 * ‖g‖ ^ 2) := by rw [hc4]; ring
    _ ≤ _ := hint.trans hW

theorem solution {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Set E) (d : ℕ) (hM : IsSubmanifold 1 d M)
    (R : E → E → E) (hR : ZORiem.RGD.IsRetraction M R) (hRmeas : Measurable (Function.uncurry R))
    (hPmeas : Measurable (fun x : E => (tangentSpace M x).starProjection))
    {Ξ : Type*} [MeasurableSpace Ξ] (Pξ : Measure Ξ) [IsProbabilityMeasure Pξ]
    (F : E → Ξ → ℝ) (hFmeas : Measurable (Function.uncurry F))
    (f : E → ℝ) (hf : Differentiable ℝ f) (L : ℝ) (hL : 0 < L)
    (hF21 : ∀ᵐ ξ ∂Pξ, Differentiable ℝ (fun y => F y ξ) ∧
      ∀ x ∈ M, ∀ η ∈ tangentSpace M x,
        |F (R x η) ξ - F x ξ - ⟪ZORiem.RGD.rgrad M (fun y => F y ξ) x, η⟫_ℝ| ≤ L / 2 * ‖η‖ ^ 2)
    (σ : ℝ)
    (hA23 : ∀ x ∈ M,
      Integrable (fun ξ => F x ξ) Pξ ∧ ∫ ξ, F x ξ ∂Pξ = f x ∧
      Integrable (fun ξ => ZORiem.RGD.rgrad M (fun y => F y ξ) x) Pξ ∧
      ∫ ξ, ZORiem.RGD.rgrad M (fun y => F y ξ) x ∂Pξ = ZORiem.RGD.rgrad M f x ∧
      ∫⁻ ξ, ENNReal.ofReal (‖ZORiem.RGD.rgrad M (fun y => F y ξ) x - ZORiem.RGD.rgrad M f x‖ ^ 2) ∂Pξ ≤
        ENNReal.ofReal (σ ^ 2))
    (xstar : E) (hxstar : xstar ∈ M) (hmin : ∀ y ∈ M, f xstar ≤ f y)
    (x₀ : E) (hx₀ : x₀ ∈ M) (mu : ℝ) (hmu : 0 < mu)
    (m : ℕ) (hm : 16 * (d + 4) ≤ m) (N : ℕ) :
    (1 / ((N : ℝ≥0∞) + 1)) * ∑ k ∈ Finset.range (N + 1),
        ∫⁻ ω, ENNReal.ofReal (‖ZORiem.RGD.rgrad M f (iterate M R F mu (1 / L) m x₀ k ω)‖ ^ 2)
          ∂(pathLaw E Pξ m) ≤
      ENNReal.ofReal (4 * L * (f x₀ - f xstar) / ((N : ℝ) + 1) +
        (2 * mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 + 16 * ((d : ℝ) + 4) / m * σ ^ 2)) := by
  classical
  set η := 1 / L with hη
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hm1 : 1 ≤ m := le_trans (by omega) hm
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hη0 : 0 < η := by rw [hη]; positivity
  set γ := batchLaw E Pξ m with hγ
  set P : Measure (ℕ → Fin m → E × Ξ) := pathLaw E Pξ m with hP
  have hPeq : P = Measure.infinitePi (fun _ : ℕ => γ) := rfl
  haveI : IsProbabilityMeasure P := by rw [hPeq]; infer_instance
  set X := iterate M R F mu η m x₀ with hX
  have hX0 : ∀ ω, X 0 ω = x₀ := fun ω => rfl
  have hXs : ∀ k ω, X (k + 1) ω =
      R (X k ω) (-η • zoGradBatch M R F mu m (X k ω) (ω k)) :=
    fun k ω => rfl
  have hXM : ∀ k ω, X k ω ∈ M := by
    intro k
    induction k with
    | zero => intro ω; rw [hX0]; exact hx₀
    | succ k ih =>
      intro ω
      rw [hXs]
      exact (hR _ (ih ω)).1 _ (Submodule.smul_mem _ _ (zoB_mem M R F mu m _ _))
  have hzm := zoB_measurable M R hRmeas hPmeas F hFmeas mu m
  have hfm : Measurable f := hf.continuous.measurable
  have hXmeas : ∀ k, Measurable (X k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      have : X (k + 1) = fun ω => R (X k ω) (-η • zoGradBatch M R F mu m (X k ω) (ω k)) :=
        funext (hXs k)
      rw [this]
      refine hRmeas.comp (ih.prodMk ?_)
      exact (hzm.comp (ih.prodMk (measurable_pi_apply k))).const_smul _
  obtain ⟨ω0⟩ := nonempty_of_isProbabilityMeasure γ
  have hdep : ∀ k (ω ω' : ℕ → Fin m → E × Ξ), (∀ i < k, ω i = ω' i) → X k ω = X k ω' := by
    intro k
    induction k with
    | zero => intro ω ω' _; rw [hX0, hX0]
    | succ k ih =>
      intro ω ω' h
      rw [hXs, hXs, ih ω ω' (fun i hi => h i (by omega)), h k (by omega)]
  have hind : ∀ k, IndepFun (X k) (fun ω : ℕ → Fin m → E × Ξ => ω k) P := by
    intro k
    have hi : iIndepFun (fun (i : ℕ) (ω : ℕ → Fin m → E × Ξ) => ω i) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ => γ) (X := fun _ x => x) (fun _ => measurable_id)
    have h2 := hi.indepFun_finset (Finset.range k) {k} (by simp) (fun i => measurable_pi_apply i)
    let φ : (↥(Finset.range k) → Fin m → E × Ξ) → E := fun y =>
      X k (fun i => if h : i < k then y ⟨i, Finset.mem_range.2 h⟩ else ω0)
    let ψ : (↥({k} : Finset ℕ) → Fin m → E × Ξ) → Fin m → E × Ξ :=
      fun z => z ⟨k, Finset.mem_singleton_self k⟩
    have hφ : Measurable φ := by
      refine (hXmeas k).comp (measurable_pi_iff.2 fun i => ?_)
      by_cases h : i < k
      · simp only [h, dite_true]; exact measurable_pi_apply _
      · simp only [h, dite_false]; exact measurable_const
    have hψ : Measurable ψ := measurable_pi_apply _
    have h3 := h2.comp hφ hψ
    have e1 : (φ ∘ fun ω (i : ↥(Finset.range k)) => ω i) = X k := by
      funext ω
      simp only [Function.comp, φ]
      exact (hdep k _ _ (fun i hi => by simp [hi])).symm
    have e2 : (ψ ∘ fun ω (j : ↥({k} : Finset ℕ)) => ω j) = fun ω : ℕ → Fin m → E × Ξ => ω k := rfl
    rw [e1, e2] at h3
    exact h3
  have hindL : ∀ k (H : E × (Fin m → E × Ξ) → ℝ≥0∞), Measurable H →
      ∫⁻ ω, H (X k ω, ω k) ∂P = ∫⁻ ω, ∫⁻ u, H (X k ω, u) ∂γ ∂P := by
    intro k H hH
    have hm' := (hind k).map_prod_eq_prod_map_map (hXmeas k).aemeasurable
      (measurable_pi_apply k).aemeasurable
    have hlaw : P.map (fun ω : ℕ → Fin m → E × Ξ => ω k) = γ := by
      rw [hPeq]; exact Measure.infinitePi_map_eval _ k
    rw [hlaw] at hm'
    have hmeasP : Measurable (fun ω : ℕ → Fin m → E × Ξ => (X k ω, ω k)) :=
      (hXmeas k).prodMk (measurable_pi_apply k)
    calc ∫⁻ ω, H (X k ω, ω k) ∂P = ∫⁻ p, H p ∂(P.map fun ω => (X k ω, ω k)) :=
          (lintegral_map hH hmeasP).symm
      _ = ∫⁻ p, H p ∂((P.map (X k)).prod γ) := by rw [hm']
      _ = ∫⁻ a, ∫⁻ u, H (a, u) ∂γ ∂(P.map (X k)) := lintegral_prod _ hH.aemeasurable
      _ = ∫⁻ ω, ∫⁻ u, H (X k ω, u) ∂γ ∂P :=
          lintegral_map (hH.lintegral_prod_right') (hXmeas k)
  let H : E × (Fin m → E × Ξ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (f (R p.1 (-η • zoGradBatch M R F mu m p.1 p.2)) - f xstar)
  have hHm : Measurable H := by
    refine ENNReal.measurable_ofReal.comp ?_
    refine Measurable.sub (hfm.comp ?_) measurable_const
    exact hRmeas.comp (measurable_fst.prodMk (hzm.const_smul _))
  set V : ℝ := mu ^ 2 * L ^ 2 * ((d : ℝ) + 6) ^ 3 + 8 * ((d : ℝ) + 4) / m * σ ^ 2 with hV
  have hV0 : 0 ≤ V := by rw [hV]; positivity
  set B : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, ENNReal.ofReal (f (X k ω) - f xstar) ∂P with hB
  set A : ℕ → ℝ≥0∞ := fun k => ∫⁻ ω, ENNReal.ofReal (‖rgrad M f (X k ω)‖ ^ 2) ∂P with hA
  set c : ℝ≥0∞ := ENNReal.ofReal (η / 4) with hc
  set K : ℝ≥0∞ := ENNReal.ofReal (η / 2 * V) with hK
  have hstep : ∀ k, B (k + 1) + c * A k ≤ B k + K := by
    intro k
    have h1 : B (k + 1) = ∫⁻ ω, ∫⁻ u, H (X k ω, u) ∂γ ∂P := by
      rw [← hindL k H hHm]
      refine lintegral_congr fun ω => ?_
      simp only [hXs]
      rfl
    have h2 : c * A k = ∫⁻ ω, ENNReal.ofReal (η / 4 * ‖rgrad M f (X k ω)‖ ^ 2) ∂P := by
      rw [hA]
      simp only
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun ω => ?_
      rw [ENNReal.ofReal_mul (by positivity)]
    have hΨ : Measurable (fun x : E => ∫⁻ u, H (x, u) ∂γ) := hHm.lintegral_prod_right'
    have hm2 : Measurable (fun ω => ∫⁻ u, H (X k ω, u) ∂γ) := hΨ.comp (hXmeas k)
    rw [h1, h2]
    refine le_trans (le_of_eq (lintegral_add_left hm2 _).symm) ?_
    calc ∫⁻ ω, (∫⁻ u, H (X k ω, u) ∂γ + ENNReal.ofReal (η / 4 * ‖rgrad M f (X k ω)‖ ^ 2)) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (f (X k ω) - f xstar) + K) ∂P := by
          refine lintegral_mono fun ω => ?_
          have := batch_step M d hM R hR Pξ F hFmeas f hf L hL hF21 σ hA23 xstar hmin mu hmu m hm
            η hη (X k ω) (hXM k ω)
          have hfx : 0 ≤ f (X k ω) - f xstar := by linarith [hmin _ (hXM k ω)]
          rw [hK, ← ENNReal.ofReal_add hfx (by positivity)]
          exact this
      _ = B k + K := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hB0 : B 0 = ENNReal.ofReal (f x₀ - f xstar) := by
    simp only [hB, hX0, lintegral_const, measure_univ, mul_one]
  have hclaim : ∀ k, B k + c * ∑ j ∈ Finset.range k, A j ≤
      ENNReal.ofReal (f x₀ - f xstar) + (k : ℝ≥0∞) * K := by
    intro k
    induction k with
    | zero => simp [hB0]
    | succ k ih =>
      calc B (k + 1) + c * ∑ j ∈ Finset.range (k + 1), A j
          = (B (k + 1) + c * A k) + c * ∑ j ∈ Finset.range k, A j := by
            rw [Finset.sum_range_succ]; ring
        _ ≤ (B k + K) + c * ∑ j ∈ Finset.range k, A j := add_le_add_left (hstep k) _
        _ = (B k + c * ∑ j ∈ Finset.range k, A j) + K := by ring
        _ ≤ (ENNReal.ofReal (f x₀ - f xstar) + (k : ℝ≥0∞) * K) + K := by gcongr
        _ = ENNReal.ofReal (f x₀ - f xstar) + ((k + 1 : ℕ) : ℝ≥0∞) * K := by
            push_cast; ring
  have hS : c * ∑ j ∈ Finset.range (N + 1), A j ≤
      ENNReal.ofReal (f x₀ - f xstar) + ((N + 1 : ℕ) : ℝ≥0∞) * K :=
    le_trans le_add_self (hclaim (N + 1))
  have hF0 : 0 ≤ f x₀ - f xstar := by linarith [hmin x₀ hx₀]
  have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hcc : ENNReal.ofReal (4 / η) * c = 1 := by
    rw [hc, ← ENNReal.ofReal_mul (by positivity)]
    have : 4 / η * (η / 4) = 1 := by field_simp
    rw [this, ENNReal.ofReal_one]
  have hS2 : ∑ j ∈ Finset.range (N + 1), A j ≤
      ENNReal.ofReal ((4 / η) * ((f x₀ - f xstar) + ((N : ℝ) + 1) * (η / 2 * V))) := by
    calc ∑ j ∈ Finset.range (N + 1), A j
        = ENNReal.ofReal (4 / η) * (c * ∑ j ∈ Finset.range (N + 1), A j) := by
          rw [← mul_assoc, hcc, one_mul]
      _ ≤ ENNReal.ofReal (4 / η) *
            (ENNReal.ofReal (f x₀ - f xstar) + ((N + 1 : ℕ) : ℝ≥0∞) * K) := by gcongr
      _ = ENNReal.ofReal ((4 / η) * ((f x₀ - f xstar) + ((N : ℝ) + 1) * (η / 2 * V))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add hF0 (by positivity),
            ENNReal.ofReal_mul (by positivity), hK]
          congr 3
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
  have hinv : (1 / ((N : ℝ≥0∞) + 1)) = ENNReal.ofReal (1 / ((N : ℝ) + 1)) := by
    rw [ENNReal.ofReal_div_of_pos hN1, ENNReal.ofReal_one,
      ENNReal.ofReal_add (by positivity) zero_le_one]
    simp
  calc (1 / ((N : ℝ≥0∞) + 1)) * ∑ k ∈ Finset.range (N + 1), A k
      ≤ ENNReal.ofReal (1 / ((N : ℝ) + 1)) *
          ENNReal.ofReal ((4 / η) * ((f x₀ - f xstar) + ((N : ℝ) + 1) * (η / 2 * V))) := by
        rw [hinv]; gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hLη : η = 1 / L := hη
        rw [hV, hLη]
        field_simp
        ring
