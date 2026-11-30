-- Prove2me | solution 1 for SSLWithoutPairs.stop_gradient_essential
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:08:48.066156+00:00
-- url     : https://prove2.me/submissions/aa17b46d-2f55-41c8-bb9b-d51443c1918f

import Mathlib
import Definitions.hex_35.hex_94.Def_SSLWithoutPairs_Basic

open MeasureTheory ProbabilityTheory Filter Topology Matrix

namespace SSLWithoutPairs

theorem _root_.solution {n₁ n₂ : ℕ} (μ : Measure (Fin n₁ → ℝ)) [IsProbabilityMeasure μ]
    (κ : Kernel (Fin n₁ → ℝ) (Fin n₁ → ℝ)) [IsMarkovKernel κ]
    (h2 : ∀ i, Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2 i ^ 2) (μ ⊗ₘ κ))
    (η : ℝ) (hη : 0 ≤ η) :
    (∀ (Wp : Matrix (Fin n₂) (Fin n₂) ℝ) (W : Matrix (Fin n₂) (Fin n₁) ℝ) (i : Fin n₂) (j : Fin n₁),
      HasDerivAt
        (fun s : ℝ => byolLoss μ κ Wp (W + s • Matrix.single i j 1) (W + s • Matrix.single i j 1))
        ((noStopH (augMeanCorr μ κ) (augCov μ κ) η Wp *ᵥ Matrix.vec W) (j, i) - η * W i j) 0) ∧
    (∀ Wp : Matrix (Fin n₂) (Fin n₂) ℝ, (noStopH (augMeanCorr μ κ) (augCov μ κ) η Wp).PosSemidef) ∧
    (∀ (Wp : ℝ → Matrix (Fin n₂) (Fin n₂) ℝ) (W G : ℝ → Matrix (Fin n₂) (Fin n₁) ℝ),
      (∀ t : ℝ, 0 ≤ t → ∀ i j, HasDerivAt
        (fun s : ℝ => byolLoss μ κ (Wp t) (W t + s • Matrix.single i j 1)
          (W t + s • Matrix.single i j 1)) (G t i j) 0) →
      HasMatDerivOn W (fun t => -G t - η • W t) →
      ∀ lam0 : ℝ, 0 < lam0 →
        (∀ t : ℝ, 0 ≤ t → lam0 ≤ minEig (noStopH (augMeanCorr μ κ) (augCov μ κ) η (Wp t))) →
        Tendsto W atTop (𝓝 0)) := by
  classical
  have psd (X X' : Matrix (Fin n₁) (Fin n₁) ℝ) (hx : X.PosSemidef)
      (hx' : X'.PosSemidef) (P : Matrix (Fin n₂) (Fin n₂) ℝ) :
      (noStopH X X' η P).PosSemidef := by
    have gram (A : Matrix (Fin n₂) (Fin n₂) ℝ) : (Aᵀ * A).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self A
    exact ((hx'.kronecker ((gram P).add Matrix.PosSemidef.one)).add
      (hx.kronecker (gram (P-1)))).add (Matrix.PosSemidef.one.smul hη)
  have decay (H : ℝ → Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ)
      (hH : ∀ t, 0 ≤ t → (H t).IsHermitian) (lam0 : ℝ) (hlam0 : 0 < lam0)
      (hmin : ∀ t, 0 ≤ t → lam0 ≤ minEig (H t)) (w : ℝ → (Fin n₁ × Fin n₂) → ℝ)
      (hw : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => w s i)
        (-(H t *ᵥ w t) i) (Set.Ici 0) t) :
      (∀ t, 0 ≤ t → l2Norm (w t) ≤ Real.exp (-lam0*t)*l2Norm (w 0)) ∧ Tendsto w atTop (𝓝 0) := by
    have ray (t : ℝ) (ht : 0 ≤ t) :
        lam0 * sqNorm (w t) ≤ w t ⬝ᵥ (H t *ᵥ w t) := by
      let B := H t - Matrix.scalar ((Fin n₁ × Fin n₂)) lam0
      have hb : B.IsHermitian := (hH t ht).sub (Matrix.isHermitian_diagonal _)
      have hp : B.PosSemidef := hb.posSemidef_iff_eigenvalues_nonneg.mpr (by
        intro i
        have hr : B.charpoly.IsRoot (hb.eigenvalues i) := by
          rw [← Polynomial.mem_roots B.charpoly_monic.ne_zero, hb.roots_charpoly_eq_eigenvalues]
          exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ_val _, rfl⟩
        have hr' : (H t).charpoly.IsRoot (hb.eigenvalues i + lam0) := by
          have eqB : B.charpoly = _ := Matrix.charpoly_sub_scalar (H t) lam0
          rw [Polynomial.IsRoot, eqB, Polynomial.eval_comp] at hr
          simpa [Polynomial.IsRoot] using hr
        have h := (hmin t ht).trans (csInf_le (Polynomial.finite_setOfPred_isRoot
          (H t).charpoly_monic.ne_zero).bddBelow hr')
        change 0 ≤ hb.eigenvalues i
        linarith)
      have hh := hp.dotProduct_mulVec_nonneg (w t)
      simpa [B, Matrix.sub_mulVec, Matrix.scalar, Matrix.mulVec_diagonal, dotProduct,
        Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, sqNorm, Finset.mul_sum,
        pow_two, mul_left_comm, sub_nonneg] using hh
    let E := fun t => Real.exp (2 * lam0 * t) * sqNorm (w t)
    let D := fun t => Real.exp (2 * lam0 * t) *
      (2 * lam0 * sqNorm (w t) - 2 * (w t ⬝ᵥ (H t *ᵥ w t)))
    have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt E (D t) (Set.Ici 0) t := by
      have h := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (hw t ht i).pow 2)
      have he := (((hasDerivAt_id t).const_mul (2 * lam0)).exp.hasDerivWithinAt).mul h
      apply he.congr_deriv
      simp only [D, sqNorm, dotProduct, id_eq, mul_one, Pi.pow_apply, Nat.cast_ofNat,
        Nat.reduceSub, pow_one]
      have hsum : (∑ i, 2 * w t i * -(H t *ᵥ w t) i) = -2 * ∑ i, w t i * (H t *ᵥ w t) i := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum]
      ring
    have ha : AntitoneOn E (Set.Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _) (fun t ht => (hd t ht).continuousWithinAt)
        (fun t ht => (hd t (interior_subset ht)).mono interior_subset) (fun t ht =>
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [ray t (interior_subset ht)]))
    have bound (t : ℝ) (ht : 0 ≤ t) : l2Norm (w t) ≤ Real.exp (-lam0 * t) * l2Norm (w 0) := by
      have h := ha (show (0:ℝ) ∈ Set.Ici 0 from by simp) ht ht
      simp [E] at h
      have hm := mul_le_mul_of_nonneg_left h (Real.exp_pos (-(2*lam0*t))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm
      have hs (s : ℝ) : 0 ≤ sqNorm (w s) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have he : Real.exp (-(2*lam0*t)) = Real.exp (-lam0*t)^2 := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      rw [he] at hm
      simpa [l2Norm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le] using Real.sqrt_le_sqrt hm
    refine ⟨bound, tendsto_pi_nhds.mpr fun i => ?_⟩
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hlam0)).mul_const (l2Norm (w 0))
    change Tendsto (fun t => w t i) atTop (𝓝 0)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      apply le_trans _ (bound t ht)
      rw [l2Norm, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (w t j)) (Finset.mem_univ i))
    · simpa [Function.comp_def, neg_mul] using he
  suffices base : (∀ (Wp : Matrix (Fin n₂) (Fin n₂) ℝ) (W : Matrix (Fin n₂) (Fin n₁) ℝ)
      (i : Fin n₂) (j : Fin n₁), HasDerivAt
      (fun s : ℝ => byolLoss μ κ Wp (W + s • Matrix.single i j 1) (W + s • Matrix.single i j 1))
      ((noStopH (augMeanCorr μ κ) (augCov μ κ) η Wp *ᵥ Matrix.vec W) (j,i) - η * W i j) 0) ∧
      (augMeanCorr μ κ).PosSemidef ∧ (augCov μ κ).PosSemidef by
    obtain ⟨grad,hx,hx'⟩ := base
    refine ⟨grad, psd _ _ hx hx', ?_⟩
    intro P W G hg hw lam hl hm
    let H := fun t => noStopH (augMeanCorr μ κ) (augCov μ κ) η (P t)
    have h := decay H (fun t _ => (psd _ _ hx hx' (P t)).isHermitian) lam hl hm
      (fun t => Matrix.vec (W t)) (by
        intro t ht ij
        obtain ⟨j,i⟩ := ij
        apply (hw t ht i j).congr_deriv
        have eqg := (hg t ht i j).unique (grad (P t) (W t) i j)
        simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
        dsimp [H]
        linarith)
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_pi_nhds.mp h.2 (j,i)
  let ν := μ ⊗ₘ (κ ×ₖ κ)
  have pull (f : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) → (Fin n₁ → ℝ)) (hf : Measurable f) (hk : (κ ×ₖ κ).map f = κ) (i : Fin n₁) :
      Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => f q.2 i ^ 2) ν := by
    have eqm : ν.map (Prod.map id f) = μ ⊗ₘ κ := by
      rw [← Measure.compProd_map hf, hk]
    have h := h2 i
    rw [← eqm] at h
    exact h.comp_aemeasurable (by fun_prop)
  have left := pull Prod.fst measurable_fst (by rw [← Kernel.fst_eq, Kernel.fst_prod])
  have right := pull Prod.snd measurable_snd (by rw [← Kernel.snd_eq, Kernel.snd_prod])
  have expand (u v : Fin n₂ → ℝ) (s : ℝ) : sqNorm (u + s • v) =
      sqNorm u + 2*s*(u ⬝ᵥ v) + s^2*sqNorm v := by
    simp only [sqNorm, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have line (u v : ((Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ)) → Fin n₂ → ℝ)
      (hu : Integrable (fun q => sqNorm (u q)) ν)
      (hv : Integrable (fun q => sqNorm (v q)) ν)
      (huv : Integrable (fun q => u q ⬝ᵥ v q) ν) :
      HasDerivAt (fun s : ℝ => (1/2 : ℝ) * ∫ q, sqNorm (u q + s • v q) ∂ν)
        (∫ q, u q ⬝ᵥ v q ∂ν) 0 := by
    simp_rw [expand]
    have integralEq (s : ℝ) : (∫ q, sqNorm (u q) + 2*s*(u q ⬝ᵥ v q) + s^2*sqNorm (v q) ∂ν) =
        (∫ q, sqNorm (u q) ∂ν) + 2*s*(∫ q, u q ⬝ᵥ v q ∂ν) + s^2*(∫ q, sqNorm (v q) ∂ν) := by
      have hsum : Integrable (fun q => sqNorm (u q) + 2*s*(u q ⬝ᵥ v q)) ν := hu.add (huv.const_mul (2*s))
      rw [integral_add hsum (hv.const_mul (s^2)), integral_add hu (huv.const_mul (2*s)),
        integral_const_mul, integral_const_mul]
    simp_rw [integralEq]
    apply ((((hasDerivAt_const 0 (∫ q, sqNorm (u q) ∂ν)).add
      (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (∫ q, u q ⬝ᵥ v q ∂ν))).add
      ((hasDerivAt_pow 2 (0:ℝ)).mul_const (∫ q, sqNorm (v q) ∂ν))).const_mul (1/2 : ℝ) ).congr_deriv
    norm_num <;> ring
  have mixed (i j : Fin n₁) : (∫ q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ), q.2.1 i * q.2.2 j ∂ν) = augMeanCorr μ κ i j := by
    have hi : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.1 i) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (left i)
    have hj : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.2 j) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (right j)
    have hh : Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.1 i * q.2.2 j) ν :=
      memLp_one_iff_integrable.mp (hj.mul hi)
    rw [Measure.integral_compProd hh]
    simp only [augMeanCorr, augMean, Kernel.prod_apply]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => integral_prod_mul (fun y : Fin n₁ → ℝ => y i) (fun y : Fin n₁ → ℝ => y j)
  have conditional (i j : Fin n₁) : ∀ᵐ x ∂μ,
      (∫ y, y i * y j ∂κ x) = augMean κ x i * augMean κ x j +
        ∫ y, (y i - augMean κ x i)*(y j-augMean κ x j) ∂κ x := by
    filter_upwards [(Measure.integrable_compProd_iff (h2 i).aestronglyMeasurable).mp (h2 i) |>.1,
      (Measure.integrable_compProd_iff (h2 j).aestronglyMeasurable).mp (h2 j) |>.1] with x hi hj
    have li : MemLp (fun y : Fin n₁ → ℝ => y i) 2 (κ x) := (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2 hi
    have lj : MemLp (fun y : Fin n₁ → ℝ => y j) 2 (κ x) := (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).2 hj
    have ai := li.integrable (by norm_num)
    have aj := lj.integrable (by norm_num)
    have aij : Integrable (fun y : Fin n₁ → ℝ => y i*y j) (κ x) := memLp_one_iff_integrable.mp (lj.mul li)
    let u := augMean κ x i
    let v := augMean κ x j
    have eq (y : Fin n₁ → ℝ) : (y i-u)*(y j-v) = (y i*y j-y i*v) - u*y j + u*v := by ring
    change _ = u*v + ∫ y, (y i-u)*(y j-v) ∂κ x
    simp_rw [eq]
    have ab : Integrable (fun y : Fin n₁ → ℝ => y i*y j-y i*v) (κ x) := aij.sub (ai.mul_const v)
    have abc : Integrable (fun y : Fin n₁ → ℝ => y i*y j-y i*v-u*y j) (κ x) := ab.sub (aj.const_mul u)
    rw [integral_add abc (integrable_const _), integral_sub ab (aj.const_mul u),
      integral_sub aij (ai.mul_const v), integral_const_mul, integral_mul_const]
    simp [u,v,augMean]
    <;> ring
  have innerInt {Y : Type} [MeasurableSpace Y] (k : Kernel (Fin n₁ → ℝ) Y) [IsMarkovKernel k]
      (g : Y → ℝ) (hg : Measurable g) (hi : Integrable (fun q : (Fin n₁ → ℝ) × Y => g q.2) (μ ⊗ₘ k)) :
      Integrable (fun x => ∫ y, g y ∂k x) μ := by
    apply Integrable.mono ((Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi).2
        (hg.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    filter_upwards with x
    exact (norm_integral_le_integral_norm _).trans (le_abs_self _)
  have raw (i j : Fin n₁) : (∫ q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ), q.2 i*q.2 j ∂(μ ⊗ₘ κ)) =
      (augMeanCorr μ κ + augCov μ κ) i j := by
    have li (k : Fin n₁) : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2 k) 2 (μ ⊗ₘ κ) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (h2 k)
    have hh : Integrable (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2 i*q.2 j) (μ ⊗ₘ κ) :=
      memLp_one_iff_integrable.mp ((li j).mul (li i))
    have hi : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.1 i) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (left i)
    have hj : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.2 j) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (right j)
    have hu := innerInt (κ ×ₖ κ) (fun y => y.1 i*y.2 j) (by fun_prop) (memLp_one_iff_integrable.mp (hj.mul hi))
    have eqm (x : Fin n₁ → ℝ) : (∫ y, y.1 i*y.2 j ∂(κ ×ₖ κ) x) = augMean κ x i*augMean κ x j := by
      rw [Kernel.prod_apply]
      exact integral_prod_mul (fun y : Fin n₁ → ℝ => y i) (fun y : Fin n₁ → ℝ => y j)
    simp_rw [eqm] at hu
    have hh' := innerInt κ (fun y => y i*y j) (by fun_prop) hh
    have eq := conditional i j
    have hv : Integrable (fun x => ∫ y, (y i-augMean κ x i)*(y j-augMean κ x j) ∂κ x) μ := (hh'.sub hu).congr (eq.mono (fun x hx => by
      dsimp only [Pi.sub_apply]; linarith only [hx]))
    rw [Measure.integral_compProd hh, integral_congr_ae eq, integral_add hu hv]
    rfl
  have sameView (i j : Fin n₁) :
      (∫ q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ), q.2.1 i*q.2.1 j ∂ν) =
      (augMeanCorr μ κ + augCov μ κ) i j := by
    let π := Prod.map (id : (Fin n₁ → ℝ) → _) (Prod.fst : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) → _)
    have he : ν.map π = μ ⊗ₘ κ := by
      dsimp [ν,π]
      rw [← Measure.compProd_map measurable_fst, ← Kernel.fst_eq, Kernel.fst_prod]
    rw [← raw, ← he]
    symm
    exact integral_map (φ := π) (by dsimp [π]; fun_prop) (by fun_prop)
  have sameOther (i j : Fin n₁) :
      (∫ q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ), q.2.2 i*q.2.2 j ∂ν) =
      (augMeanCorr μ κ + augCov μ κ) i j := by
    let π := Prod.map (id : (Fin n₁ → ℝ) → _) (Prod.snd : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) → _)
    have he : ν.map π = μ ⊗ₘ κ := by
      dsimp [ν,π]
      rw [← Measure.compProd_map measurable_snd, ← Kernel.snd_eq, Kernel.snd_prod]
    rw [← raw, ← he]
    symm
    exact integral_map (φ := π) (by dsimp [π]; fun_prop) (by fun_prop)
  let X := augMeanCorr μ κ
  let V := augCov μ κ
  let S := X + V
  have gramPSD {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω) (v : Ω → Fin n₁ → ℝ)
      (hi : ∀ i j, Integrable (fun q => v q i*v q j) ρ) :
      (Matrix.of (fun i j => ∫ q, v q i*v q j ∂ρ)).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    · ext i j; simp [mul_comm,Matrix.conjTranspose_apply,Matrix.of_apply]
    · intro w
      have hnon : 0 ≤ ∫ q, (w ⬝ᵥ v q)^2 ∂ρ := integral_nonneg (fun q => sq_nonneg _)
      have eq (q : Ω) : (w ⬝ᵥ v q)^2 = ∑ i, ∑ j, (w i*w j)*(v q i*v q j) := by
        simp only [dotProduct,pow_two,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      simp_rw [eq] at hnon
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hi i j).const_mul (w i*w j)))] at hnon
      have innerEq (i : Fin n₁) :
          (∫ q, ∑ j, (w i*w j)*(v q i*v q j) ∂ρ) = ∑ j, (w i*w j)*∫ q, v q i*v q j ∂ρ := by
        rw [integral_finsetSum _ (fun j _ => (hi i j).const_mul (w i*w j))]
        simp_rw [integral_const_mul]
      simp_rw [innerEq] at hnon
      change 0 ≤ ∑ i, w i * ∑ j, (∫ q, v q i*v q j ∂ρ) * w j
      simp only [Finset.mul_sum]
      simpa only [mul_assoc, mul_left_comm, mul_comm] using hnon
  have meanI (i j : Fin n₁) : Integrable (fun q => augMean κ q i * augMean κ q j) μ := by
    have hi : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.1 i) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (left i)
    have hj : MemLp (fun q : (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ) => q.2.2 j) 2 ν :=
      (memLp_two_iff_integrable_sq (by fun_prop)).2 (right j)
    have hu := innerInt (κ ×ₖ κ) (fun y => y.1 i*y.2 j) (by fun_prop) (memLp_one_iff_integrable.mp (hj.mul hi))
    apply hu.congr
    filter_upwards with x
    rw [Kernel.prod_apply]
    exact integral_prod_mul (fun y : Fin n₁ → ℝ => y i) (fun y : Fin n₁ → ℝ => y j)
  have hx : X.PosSemidef := gramPSD μ (augMean κ) meanI
  let Q := (Fin n₁ → ℝ) × (Fin n₁ → ℝ) × (Fin n₁ → ℝ)
  let y := fun q : Q => q.2.1
  let z := fun q : Q => q.2.2
  have ly (j : Fin n₁) : MemLp (fun q => y q j) 2 ν :=
    (memLp_two_iff_integrable_sq (by dsimp [y,Q]; fun_prop)).2 (left j)
  have lz (j : Fin n₁) : MemLp (fun q => z q j) 2 ν :=
    (memLp_two_iff_integrable_sq (by dsimp [z,Q]; fun_prop)).2 (right j)
  have linear {n : ℕ} (v : Q → Fin n → ℝ) (hv : ∀ j, MemLp (fun q => v q j) 2 ν) (a : Fin n → ℝ) :
      MemLp (fun q => a ⬝ᵥ v q) 2 ν := memLp_finsetSum _ fun j _ => (hv j).const_mul _
  have pairInt {g h : Q → ℝ} (hg : MemLp g 2 ν) (hh : MemLp h 2 ν) :
      Integrable (fun q => g q*h q) ν := memLp_one_iff_integrable.mp (hh.mul hg)
  have sumPair {n : ℕ} (a : Fin n → ℝ) (v : Q → Fin n → ℝ) (h : Q → ℝ)
      (hv : ∀ j, MemLp (fun q => v q j) 2 ν) (hh : MemLp h 2 ν) :
      (∫ q, (a ⬝ᵥ v q) * h q ∂ν) = ∑ k, a k * ∫ q, v q k * h q ∂ν := by
    simp only [dotProduct, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun j _ => (pairInt (hv j) hh).const_mul (a j))]
    simp_rw [integral_const_mul]
    rfl
  have symX (i j : Fin n₁) : X i j = X j i := by simp [X,augMeanCorr,mul_comm]
  have mixed' (i j : Fin n₁) : (∫ q, z q i*y q j ∂ν) = X i j := by
    simp_rw [mul_comm (z _ i)]
    rw [mixed]
    exact symX j i
  have ld (i : Fin n₁) : MemLp (fun q => y q i-z q i) 2 ν := (ly i).sub (lz i)
  have eqV (i j : Fin n₁) : (∫ q, (y q i-z q i)*(y q j-z q j) ∂ν) = 2*V i j := by
    have e (q : Q) : (y q i-z q i)*(y q j-z q j) =
        (y q i*y q j-z q i*y q j) - y q i*z q j + z q i*z q j := by ring
    simp_rw [e]
    have h1 : Integrable (fun q => y q i*y q j-z q i*y q j) ν := (pairInt (ly i) (ly j)).sub (pairInt (lz i) (ly j))
    have h2' : Integrable (fun q => y q i*y q j-z q i*y q j-y q i*z q j) ν := h1.sub (pairInt (ly i) (lz j))
    rw [integral_add h2' (pairInt (lz i) (lz j)), integral_sub h1 (pairInt (ly i) (lz j)),
      integral_sub (pairInt (ly i) (ly j)) (pairInt (lz i) (ly j)), mixed', mixed, sameView, sameOther]
    dsimp [X,V,Matrix.add_apply]
    ring
  have hv : V.PosSemidef := by
    have h := (gramPSD ν (fun q i => y q i-z q i) (fun i j => pairInt (ld i) (ld j))).smul
      (by norm_num : (0:ℝ) ≤ 1/2)
    convert h using 1
    ext i j
    simp [Matrix.smul_apply, Matrix.of_apply, eqV]
  refine ⟨?_,hx,hv⟩
  intro Wp W i j
  let Wa := W
  let u := fun q : Q => Wp *ᵥ (W *ᵥ y q) - Wa *ᵥ z q
  let G := (Wp*W)*S - Wa*X
  have lu (i : Fin n₂) : MemLp (fun q => u q i) 2 ν := (linear _ (fun j => linear _ ly (W j)) (Wp i)).sub
    (linear _ lz (Wa i))
  have cov (i : Fin n₂) (j : Fin n₁) : (∫ q, u q i * y q j ∂ν) = G i j := by
    have e (q : Q) : u q i * y q j =
        (((Wp*W) i ⬝ᵥ y q) * y q j) - ((Wa i ⬝ᵥ z q) * y q j) := by
      simp [u, Matrix.mulVec_mulVec, sub_mul, Matrix.mulVec]
    simp_rw [e]
    rw [integral_sub (pairInt (linear y ly ((Wp*W) i)) (ly j)) (pairInt (linear z lz (Wa i)) (ly j)),
      sumPair _ _ _ ly (ly j), sumPair _ _ _ lz (ly j)]
    have asym (k : Fin n₁) : (∫ q, z q k*y q j ∂ν) = X k j := by
      simp_rw [mul_comm (z _ k)]
      rw [mixed]
      simp [X,augMeanCorr,mul_comm]
    simp_rw [asym]
    change (∑ k, (Wp*W) i k * ∫ q, q.2.1 k*q.2.1 j ∂ν) - _ = _
    simp_rw [sameView]
    rfl
  have derivLine (v : Q → Fin n₂ → ℝ) (lv : ∀ i, MemLp (fun q => v q i) 2 ν) :
      HasDerivAt (fun s : ℝ => (1/2 : ℝ)* ∫ q, sqNorm (u q+s • v q) ∂ν)
        (∑ i, ∫ q, u q i*v q i ∂ν) 0 := by
    have normInt (a : Q → Fin n₂ → ℝ) (la : ∀ i, MemLp (fun q => a q i) 2 ν) :
        Integrable (fun q => sqNorm (a q)) ν :=
      integrable_finsetSum _ (fun i _ => (memLp_two_iff_integrable_sq (la i).aestronglyMeasurable).mp (la i))
    have h := line u v (normInt u lu) (normInt v lv)
      (integrable_finsetSum _ (fun i _ => pairInt (lu i) (lv i)))
    exact h.congr_deriv (integral_finsetSum _ (fun i _ => pairInt (lu i) (lv i)))
  have covZ (i : Fin n₂) (j : Fin n₁) : (∫ q, u q i*z q j ∂ν) = ((Wp*W)*X-W*S) i j := by
    have e (q : Q) : u q i * z q j =
        (((Wp*W) i ⬝ᵥ y q) * z q j) - ((Wa i ⬝ᵥ z q) * z q j) := by
      simp [u, Matrix.mulVec_mulVec, sub_mul, Matrix.mulVec]
    simp_rw [e]
    rw [integral_sub (pairInt (linear y ly ((Wp*W) i)) (lz j)) (pairInt (linear z lz (Wa i)) (lz j)),
      sumPair _ _ _ ly (lz j), sumPair _ _ _ lz (lz j)]
    change (∑ k, (Wp*W) i k * ∫ q, q.2.1 k*q.2.2 j ∂ν) - (∑ k, Wa i k * ∫ q, q.2.2 k*q.2.2 j ∂ν) = _
    simp_rw [mixed, sameOther]
    rfl
  let v := fun q : Q => Wp *ᵥ (Matrix.single i j (1:ℝ) *ᵥ y q) - Matrix.single i j (1:ℝ) *ᵥ z q
  have lv (k : Fin n₂) : MemLp (fun q => v q k) 2 ν :=
    (linear _ (fun a => linear _ ly ((Matrix.single i j 1) a)) (Wp k)).sub (linear _ lz ((Matrix.single i j 1) k))
  have eq : (fun s : ℝ => byolLoss μ κ Wp (W+s • Matrix.single i j 1) (W+s • Matrix.single i j 1)) =
      (fun s : ℝ => (1/2 : ℝ)* ∫ q, sqNorm (u q+s • v q) ∂ν) := by
    funext s
    simp only [byolLoss,u,v,y,z,ν,Wa,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.mulVec_add,Matrix.mulVec_smul,smul_sub]
    congr 1
    apply integral_congr_ae
    filter_upwards with q
    congr 1
    abel
  rw [eq]
  apply (derivLine v lv).congr_deriv
  have e1 (q : Q) (k : Fin n₂) : (Wp *ᵥ (Matrix.single i j (1:ℝ) *ᵥ y q)) k = Wp k i * y q j := by
    rw [Matrix.single_mulVec, one_mul]
    change (Wp *ᵥ Pi.single i (y q j)) k = _
    rw [Matrix.mulVec_single]
    rfl
  have coeff (k : Fin n₂) : (∫ q, u q k*v q k ∂ν) =
      Wp k i*G k j - (if k = i then ((Wp*W)*X-W*S) i j else 0) := by
    simp only [v,Pi.sub_apply,e1]
    by_cases hk : k = i
    · subst k
      simp only [Matrix.single_mulVec,Function.update_self,one_mul,mul_sub,if_pos rfl]
      simp_rw [mul_left_comm (u _ i)]
      rw [integral_sub ((pairInt (lu i) (ly j)).const_mul _) (pairInt (lu i) (lz j)),
        integral_const_mul,cov,covZ]
      simp
    · simp only [Matrix.single_mulVec,Function.update_of_ne hk,Pi.zero_apply,
        sub_zero,if_neg hk]
      simp_rw [mul_left_comm (u _ k),integral_const_mul,cov]
  simp_rw [coeff]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have sX : Xᵀ = X := by ext a b; exact symX _ _
  have sV : Vᵀ = V := by simpa using hv.isHermitian.eq
  have mat : Wpᵀ*G-((Wp*W)*X-W*S) =
      (Wpᵀ*Wp+1)*W*Vᵀ + ((Wp-1)ᵀ*(Wp-1))*W*Xᵀ := by
    dsimp [G,S,Wa]
    rw [sX,sV,Matrix.transpose_sub,Matrix.transpose_one]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  change (Wpᵀ*G-((Wp*W)*X-W*S)) i j = _
  rw [mat]
  simp [noStopH,Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.kronecker_mulVec_vec, Matrix.vec,
    Matrix.add_apply, X,V]

end SSLWithoutPairs
