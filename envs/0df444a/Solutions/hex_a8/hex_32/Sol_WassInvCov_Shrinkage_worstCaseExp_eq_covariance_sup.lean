-- Prove2me | solution 1 for WassInvCov.Shrinkage.worstCaseExp_eq_covariance_sup
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T23:42:33.505257+00:00
-- url     : https://prove2.me/submissions/ecb9ecdb-06c4-42a0-b6fa-07407fd50181

import Mathlib
import Definitions.hex_6a.hex_0c.Def_WassInvCov_Shrinkage_Setting


open MeasureTheory ProbabilityTheory

/-- Every coupling of centered finite-dimensional Gaussian measures has finite
squared Euclidean transportation cost; the ENNReal cost equals the real integral. -/
theorem gaussian_coupling_cost_ofReal {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ}
    {π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))}
    (hA : π.map Prod.fst = multivariateGaussian 0 A)
    (hB : π.map Prod.snd = multivariateGaussian 0 B) :
    (∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ (2 : ℝ)) ∂π) =
      ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ (2 : ℕ) ∂π) := by
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p)) 2 π :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) A)).comp_measurePreserving
       ⟨measurable_fst, hA⟩
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p)) 2 π :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) B)).comp_measurePreserving
       ⟨measurable_snd, hB⟩
  have hi : Integrable (fun z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) =>
      ‖z.1 - z.2‖ ^ (2 : ℕ)) π := by
    refine MemLp.integrable_norm_pow ?_ (by decide : (2 : ℕ) ≠ 0)
    norm_cast
    exact hfst.sub hsnd
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  simp only [Real.rpow_two]


open scoped RealInnerProductSpace

theorem gaussian_norm_square_trace {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) :
    (∫ z : EuclideanSpace ℝ (Fin p), ‖z‖ ^ (2 : ℕ) ∂multivariateGaussian 0 A) = A.trace := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) A
  have hl (i : Fin p) : MemLp (fun z : EuclideanSpace ℝ (Fin p) => z.ofLp i) 2 μ :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hcoord (i : Fin p) :
      (∫ z : EuclideanSpace ℝ (Fin p), z.ofLp i ∂μ) = 0 := by
    change (∫ z, EuclideanSpace.proj i z ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_id_comm]
    · rw [integral_id_multivariateGaussian, map_zero]
    · exact IsGaussian.integrable_id
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => by simpa [Real.norm_eq_abs, sq_abs, μ] using (hl i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  have hh := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin p))) hA i i
  rw [covariance_eq_sub (hl i) (hl i), hcoord i, zero_mul, sub_zero] at hh
  simpa only [pow_two, Pi.mul_apply, μ] using hh

theorem gaussian_coupling_cost_trace {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hAP : A.PosSemidef) (hBP : B.PosSemidef)
    {π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))}
    (hA : π.map Prod.fst = multivariateGaussian 0 A)
    (hB : π.map Prod.snd = multivariateGaussian 0 B) :
    (∫ z, ‖z.1-z.2‖ ^ (2 : ℕ) ∂π) =
      A.trace + B.trace - 2 * (∫ z, ⟪z.1,z.2⟫ ∂π) := by
  have hfst : MemLp (Prod.fst : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p)) 2 π :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) A)).comp_measurePreserving
     ⟨measurable_fst, hA⟩
  have hsnd : MemLp (Prod.snd : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) →
      EuclideanSpace ℝ (Fin p)) 2 π :=
    (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) B)).comp_measurePreserving
     ⟨measurable_snd, hB⟩
  have h₁ := hfst.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have h₂ := hsnd.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have h₃ := (hfst.sub hsnd).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hEq (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) :
      ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - ‖z.1-z.2‖ ^ 2 = 2 * ⟪z.1,z.2⟫ := by
    rw [norm_sub_sq_real]
    ring
  have h := integral_sub (h₁.add h₂) h₃
  simp only [Pi.add_apply, Pi.sub_apply] at h
  simp_rw [hEq] at h
  rw [integral_const_mul, integral_add h₁ h₂] at h
  have hfa : (∫ z, ‖z.1‖ ^ 2 ∂π) = A.trace := by
    rw [← gaussian_norm_square_trace hAP, ← hA, integral_map measurable_fst.aemeasurable (by fun_prop)]
  have hsb : (∫ z, ‖z.2‖ ^ 2 ∂π) = B.trace := by
    rw [← gaussian_norm_square_trace hBP, ← hB, integral_map measurable_snd.aemeasurable (by fun_prop)]
  rw [hfa, hsb] at h
  linarith only [h]


open WassersteinDRO.Gelbrich WassInvCov.Shrinkage

/-- The remaining transport step is an attained upper bound on cross inner-product expectation. -/
theorem gaussian_quadratic_dist_of_cross_optimum {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hAP : A.PosSemidef) (hBP : B.PosSemidef)
    (hupper : ∀ (π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))),
      π.map Prod.fst = multivariateGaussian 0 A →
      π.map Prod.snd = multivariateGaussian 0 B →
      (∫ z, ⟪z.1,z.2⟫ ∂π) ≤ (psdSqrt (psdSqrt B * A * psdSqrt B)).trace)
    (hattain : ∃ π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)),
      π.map Prod.fst = multivariateGaussian 0 A ∧
      π.map Prod.snd = multivariateGaussian 0 B ∧
      (∫ z, ⟪z.1,z.2⟫ ∂π) = (psdSqrt (psdSqrt B * A * psdSqrt B)).trace) :
    wassersteinDistance 2 (multivariateGaussian 0 A) (multivariateGaussian 0 B) =
      ENNReal.ofReal (WS A B) := by
  let E := EuclideanSpace ℝ (Fin p)
  let G := (psdSqrt (psdSqrt B * A * psdSqrt B)).trace
  let C := A.trace + B.trace - 2 * G
  have hcost (π : Measure (E × E)) (ha : π.map Prod.fst = multivariateGaussian 0 A)
      (hb : π.map Prod.snd = multivariateGaussian 0 B) :
      (∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖ ^ (2 : ℝ)) ∂π) =
        ENNReal.ofReal (A.trace + B.trace - 2 * (∫ z, ⟪z.1,z.2⟫ ∂π)) := by
    rw [gaussian_coupling_cost_ofReal ha hb, gaussian_coupling_cost_trace hAP hBP ha hb]
  obtain ⟨π, ha, hb, hp⟩ := hattain
  have hcp : C = ∫ z, ‖z.1-z.2‖ ^ (2 : ℕ) ∂π := by
    rw [gaussian_coupling_cost_trace hAP hBP ha hb, hp]
  have hc : 0 ≤ C := by rw [hcp]; exact integral_nonneg fun _ => sq_nonneg _
  have hinf :
      (⨅ (κ : Measure (E × E))
        (_ : κ.map Prod.fst = multivariateGaussian 0 A ∧ κ.map Prod.snd = multivariateGaussian 0 B),
          ∫⁻ z, ENNReal.ofReal (‖z.1-z.2‖ ^ (2 : ℝ)) ∂κ) = ENNReal.ofReal C := by
    apply le_antisymm
    · apply iInf_le_of_le π
      apply iInf_le_of_le ⟨ha,hb⟩
      rw [hcost π ha hb, hp]
    · refine le_iInf fun κ => le_iInf fun hK => ?_
      rw [hcost κ hK.1 hK.2]
      apply ENNReal.ofReal_le_ofReal
      have hh := hupper κ hK.1 hK.2
      change (∫ z, ⟪z.1,z.2⟫ ∂κ) ≤ G at hh
      dsimp [C]
      linarith only [hh]
  unfold wassersteinDistance
  rw [hinf, ENNReal.ofReal_rpow_of_nonneg hc (by positivity)]
  congr 1
  exact (Real.sqrt_eq_rpow C).symm



open MeasureTheory ProbabilityTheory Matrix

private theorem gaussian_coord_memLp {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    MemLp (fun x : EuclideanSpace ℝ (Fin p) => x.ofLp i) 2 (multivariateGaussian 0 S) := by
  exact (IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S)).continuousLinearMap_comp
    (EuclideanSpace.proj (𝕜 := ℝ) i)

private theorem gaussian_coord_mean {p : ℕ} (S : Matrix (Fin p) (Fin p) ℝ) (i : Fin p) :
    (∫ x : EuclideanSpace ℝ (Fin p), x.ofLp i ∂multivariateGaussian 0 S) = 0 := by
  change (∫ x, EuclideanSpace.proj i x ∂multivariateGaussian 0 S) = 0
  rw [ContinuousLinearMap.integral_comp_id_comm]
  · rw [integral_id_multivariateGaussian, map_zero]
  · exact IsGaussian.integrable_id

private theorem gaussian_coord_second {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (i j : Fin p) :
    (∫ x : EuclideanSpace ℝ (Fin p), x.ofLp i * x.ofLp j ∂multivariateGaussian 0 S) = S i j := by
  have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin p))) hS i j
  rw [covariance_eq_sub (gaussian_coord_memLp S i) (gaussian_coord_memLp S j),
    gaussian_coord_mean S i, zero_mul, sub_zero] at h
  exact h

theorem centered_gaussian_frob {p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (X : Matrix (Fin p) (Fin p) ℝ) :
    (∫ x : EuclideanSpace ℝ (Fin p), WassMMSE.Sandwich.frob (Matrix.vecMulVec x.ofLp x.ofLp) X
      ∂multivariateGaussian 0 S) = WassMMSE.Sandwich.frob S X := by
  simp only [WassMMSE.Sandwich.frob, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.vecMulVec_apply]
  let M := multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) S
  have hi (j i : Fin p) :
      Integrable (fun x : EuclideanSpace ℝ (Fin p) => (x.ofLp j * x.ofLp i) * X j i) M := by
    exact ((gaussian_coord_memLp S j).integrable_mul (gaussian_coord_memLp S i)).mul_const _
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi j i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi j i)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_mul_const, gaussian_coord_second hS]

open WassInvCov.Shrinkage

theorem covariance_sup_of_gaussian_distance {p : ℕ} (ρ : ℝ) (hρ : 0 ≤ ρ)
    (Sh X : Matrix (Fin p) (Fin p) ℝ)
    (hDist : ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef →
       WassersteinDRO.Gelbrich.wassersteinDistance 2
         (multivariateGaussian 0 S) (multivariateGaussian 0 Sh) = ENNReal.ofReal (WS S Sh)) :
    worstCaseExp ρ Sh X =
      ⨆ (S : Matrix (Fin p) (Fin p) ℝ) (_ : S.PosSemidef ∧ WS S Sh ≤ ρ),
        ((WassMMSE.Sandwich.frob S X : ℝ) : EReal) := by
  unfold worstCaseExp
  apply le_antisymm
  · refine iSup_le fun Q => iSup_le fun hQ => ?_
    rcases hQ with ⟨S, hS, rfl, hW⟩
    rw [hDist S hS, ENNReal.ofReal_le_ofReal_iff hρ] at hW
    rw [centered_gaussian_frob hS]
    exact le_iSup_of_le S (le_iSup (fun _ : S.PosSemidef ∧ WS S Sh ≤ ρ =>
      ((WassMMSE.Sandwich.frob S X : ℝ) : EReal)) ⟨hS, hW⟩)
  · refine iSup_le fun S => iSup_le fun hS => ?_
    have hW : multivariateGaussian 0 S ∈ ambiguitySet ρ Sh := by
      refine ⟨S, hS.1, rfl, ?_⟩
      rw [hDist S hS.1]
      exact ENNReal.ofReal_le_ofReal hS.2
    rw [← centered_gaussian_frob hS.1]
    exact le_iSup_of_le (multivariateGaussian 0 S) (le_iSup
      (fun _ : multivariateGaussian 0 S ∈ ambiguitySet ρ Sh =>
        ((∫ x, WassMMSE.Sandwich.frob (Matrix.vecMulVec x.ofLp x.ofLp) X
          ∂multivariateGaussian 0 S : ℝ) : EReal)) hW)


open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

private noncomputable def gaussianRestrictCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ → ι) : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
  (show EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ from
    { toFun := fun x => WithLp.toLp 2 (fun i => x.ofLp (e i))
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }).toContinuousLinearMap

@[simp] private theorem gaussianRestrictCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : κ → ι) (x : EuclideanSpace ℝ ι) (i : κ) :
    (gaussianRestrictCLM e x).ofLp i = x.ofLp (e i) := rfl

private theorem gaussianRestrictCLM_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (e : κ → ι) :
    (multivariateGaussian 0 S).map (gaussianRestrictCLM e) =
      multivariateGaussian 0 (S.submatrix e e) := by
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian, map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun κ ℝ).toBasis fun i j => ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have h (i : κ) :
        (fun u : EuclideanSpace ℝ κ => ⟪(EuclideanSpace.basisFun κ ℝ).toBasis i, u⟫) ∘
          gaussianRestrictCLM e = fun u => u.ofLp (e i) := by
      ext u
      simp [PiLp.inner_apply]
    simp_rw [h, covariance_eval_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian (hS.submatrix _)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

private theorem centered_gaussian_coordinate_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D : Matrix ι ι ℝ} (hD : D.PosSemidef) (i j : ι) :
    (∫ x : EuclideanSpace ℝ ι, x.ofLp i * x.ofLp j ∂multivariateGaussian 0 D) = D i j := by
  have hLp (k : ι) :
      MemLp (fun x : EuclideanSpace ℝ ι => x.ofLp k) 2 (multivariateGaussian 0 D) :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) k)
  have hzero (k : ι) : (∫ x : EuclideanSpace ℝ ι, x.ofLp k ∂multivariateGaussian 0 D) = 0 := by
    change (∫ x, EuclideanSpace.proj k x ∂multivariateGaussian 0 D) = 0
    rw [ContinuousLinearMap.integral_comp_id_comm]
    · rw [integral_id_multivariateGaussian, map_zero]
    · exact IsGaussian.integrable_id
  have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ ι)) hD i j
  rw [covariance_eq_sub (hLp i) (hLp j), hzero i, zero_mul, sub_zero] at h
  exact h

/-- A positive semidefinite joint covariance realizes its cross block in a Gaussian coupling. -/
theorem gaussian_block_coupling {p : ℕ} {A B C : Matrix (Fin p) (Fin p) ℝ}
    (hD : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)),
      π.map Prod.fst = multivariateGaussian 0 A ∧
      π.map Prod.snd = multivariateGaussian 0 B ∧
      (∫ z, ⟪z.1,z.2⟫ ∂π) = C.trace := by
  let E := EuclideanSpace ℝ (Fin p)
  let I := Fin p ⊕ Fin p
  let J := EuclideanSpace ℝ I
  let D := Matrix.fromBlocks A C Cᵀ B
  let μ := multivariateGaussian (0 : J) D
  let l : J →L[ℝ] E := gaussianRestrictCLM Sum.inl
  let r : J →L[ℝ] E := gaussianRestrictCLM Sum.inr
  let lift : J → E × E := fun z => (l z,r z)
  have hmeas : Measurable lift := l.continuous.measurable.prodMk r.continuous.measurable
  refine ⟨μ.map lift, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hmeas]
    change μ.map l = _
    have h := gaussianRestrictCLM_map hD (Sum.inl : Fin p → I)
    rw [show D.submatrix Sum.inl Sum.inl = A by ext i j; rfl] at h
    exact h
  · rw [Measure.map_map measurable_snd hmeas]
    change μ.map r = _
    have h := gaussianRestrictCLM_map hD (Sum.inr : Fin p → I)
    rw [show D.submatrix Sum.inr Sum.inr = B by ext i j; rfl] at h
    exact h
  rw [integral_map hmeas.aemeasurable (by fun_prop)]
  have heq (z : J) : ⟪(lift z).1,(lift z).2⟫ =
      ∑ i : Fin p, z.ofLp (Sum.inl i) * z.ofLp (Sum.inr i) := by
    change (∑ i : Fin p, (r z).ofLp i * (l z).ofLp i) = _
    exact Finset.sum_congr rfl (fun i _ => by change z.ofLp (Sum.inr i) * z.ofLp (Sum.inl i) = _; exact mul_comm _ _)
  simp_rw [heq]
  have hLp (i : I) : MemLp (fun z : J => z.ofLp i) 2 μ :=
    IsGaussian.memLp_two_id.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hi (i : Fin p) : Integrable
      (fun z : J => z.ofLp (Sum.inl i) * z.ofLp (Sum.inr i)) μ :=
    (hLp (Sum.inl i)).integrable_mul (hLp (Sum.inr i))
  rw [integral_finsetSum _ (fun i _ => hi i)]
  unfold Matrix.trace Matrix.diag
  apply Finset.sum_congr rfl
  intro i _
  exact centered_gaussian_coordinate_product hD (Sum.inl i) (Sum.inr i)


private theorem block_covariance_of_contraction {p : ℕ}
    {R T U : Matrix (Fin p) (Fin p) ℝ}
    (hR : Rᵀ = R) (hT : Tᵀ = T)
    (hU : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ * U).PosSemidef) :
    (Matrix.fromBlocks (R*R) (R*U*T) (R*U*T)ᵀ (T*T)).PosSemidef := by
  let I : Matrix (Fin p) (Fin p) ℝ := 1
  have hI : I.PosDef := Matrix.PosDef.one
  letI : Invertible I := invertibleOne
  have hc : (Matrix.fromBlocks I U Uᴴ I).PosSemidef := by
    apply (Matrix.PosDef.fromBlocks₁₁ U I hI).2
    simpa [I, Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  let W := Matrix.fromBlocks R (0 : Matrix (Fin p) (Fin p) ℝ) 0 T
  have h := hc.conjTranspose_mul_mul_same W
  simpa [W, I, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.transpose_mul, Matrix.mul_assoc, hR, hT] using h

theorem gaussian_block_attainment_of_contraction {p : ℕ}
    {A B R T U H : Matrix (Fin p) (Fin p) ℝ}
    (hR : Rᵀ = R) (hT : Tᵀ = T) (hA : R*R = A) (hB : T*T = B)
    (hU : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ * U).PosSemidef)
    (hopt : (R*T)ᵀ * U = H) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)),
      π.map Prod.fst = multivariateGaussian 0 A ∧
      π.map Prod.snd = multivariateGaussian 0 B ∧
      (∫ z, ⟪z.1,z.2⟫ ∂π) = H.trace := by
  have hD := block_covariance_of_contraction hR hT hU
  rw [hA, hB] at hD
  obtain ⟨π,ha,hb,hcross⟩ := gaussian_block_coupling hD
  refine ⟨π,ha,hb,hcross.trans ?_⟩
  rw [Matrix.trace_mul_cycle, ← hopt, Matrix.transpose_mul, hR, hT]


/-- Polar contraction without extending an eigenbasis across a kernel. -/
theorem exists_polar_contraction {p : ℕ} {M H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) (hH2 : H*H = Mᵀ*M) :
    ∃ U : Matrix (Fin p) (Fin p) ℝ, ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ * U).PosSemidef ∧
      Mᵀ * U = H := by
  classical
  let Q := hH.1.eigenvectorUnitary
  let a := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) Q
  let l := hH.1.eigenvalues
  let L := Matrix.diagonal l
  let V := Matrix.diagonal (fun i => (l i)⁻¹)
  let P := a V
  have he : H = a L := by simpa [Q,a,L,l] using hH.1.spectral_theorem
  have hp : Pᵀ = P := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    change star (a V) = a V
    rw [← map_star]
    congr 1
    exact (Matrix.isHermitian_diagonal _)
  have hL : L * L * V = L := by
    dsimp [L,V]
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : l i = 0
    · simp [h]
    · field_simp
  have hPS : ((1 : Matrix (Fin p) (Fin p) ℝ) - V * L * L * V).PosSemidef := by
    dsimp [L,V]
    rw [← Matrix.diagonal_one]
    simp only [Matrix.diagonal_mul_diagonal]
    rw [Matrix.diagonal_sub, Matrix.posSemidef_diagonal_iff]
    intro i
    change 0 ≤ 1 - (l i)⁻¹ * l i * l i * (l i)⁻¹
    by_cases h : l i = 0
    · simp [h]
    · rw [inv_mul_cancel₀ h, one_mul, mul_inv_cancel₀ h, sub_self]
  refine ⟨M*P, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hp, Matrix.mul_assoc P Mᵀ, ← Matrix.mul_assoc Mᵀ M,
      ← hH2, he, ← Matrix.mul_assoc P]
    change ((1 : Matrix (Fin p) (Fin p) ℝ) - (a V) * (a L * a L) * (a V)).PosSemidef
    have hm := hPS.mul_mul_conjTranspose_same (Q : Matrix (Fin p) (Fin p) ℝ)
    have hm' : (a ((1 : Matrix (Fin p) (Fin p) ℝ) - V*L*L*V)).PosSemidef := by
      exact hm
    simpa only [map_sub, map_one, map_mul, Matrix.mul_assoc] using hm'
  · rw [← Matrix.mul_assoc, ← hH2, he]
    change a L * a L * a V = a L
    rw [← map_mul, ← map_mul, hL]


private def jointCoordinate {p : ℕ} (i : Fin p ⊕ Fin p)
    (z : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p)) : ℝ :=
  Sum.elim (fun k => z.1.ofLp k) (fun k => z.2.ofLp k) i

/-- Any coupling of two centered Gaussians has a PSD joint second-moment block, regardless
of whether the coupling itself is Gaussian. -/
theorem gaussian_coupling_has_block {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hAP : A.PosSemidef) (hBP : B.PosSemidef)
    {π : Measure (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p))}
    (hA : π.map Prod.fst = multivariateGaussian 0 A)
    (hB : π.map Prod.snd = multivariateGaussian 0 B) :
    ∃ C : Matrix (Fin p) (Fin p) ℝ,
      (Matrix.fromBlocks A C Cᵀ B).PosSemidef ∧
      (∫ z, ⟪z.1,z.2⟫ ∂π) = C.trace := by
  let E := EuclideanSpace ℝ (Fin p)
  let I := Fin p ⊕ Fin p
  let ψ : I → E × E → ℝ := jointCoordinate
  let D : Matrix I I ℝ := fun i j => ∫ z, ψ i z * ψ j z ∂π
  let C : Matrix (Fin p) (Fin p) ℝ := fun i j => D (Sum.inl i) (Sum.inr j)
  have hLp (i : I) : MemLp (ψ i) 2 π := by
    cases i with
    | inl i =>
      exact (IsGaussian.memLp_two_id.continuousLinearMap_comp
        (μ := multivariateGaussian (0 : E) A) (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_measurePreserving
        ⟨measurable_fst, hA⟩
    | inr i =>
      exact (IsGaussian.memLp_two_id.continuousLinearMap_comp
        (μ := multivariateGaussian (0 : E) B) (EuclideanSpace.proj (𝕜 := ℝ) i)).comp_measurePreserving
        ⟨measurable_snd, hB⟩
  have hInt (i j : I) : Integrable (fun z => ψ i z * ψ j z) π :=
    (hLp i).integrable_mul (hLp j)
  have hsym : D.IsHermitian := by
    ext i j
    change D j i = D i j
    simp [D, mul_comm]
  have hD : D.PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym
    intro w
    have hp : 0 ≤ ∫ z : E × E, (∑ i : I, w i * ψ i z)^2 ∂π :=
      integral_nonneg fun _ => sq_nonneg _
    have hsq (z : E × E) :
        (∑ i : I, w i * ψ i z)^2 =
        ∑ i : I, ∑ j : I, (w i * w j) * (ψ i z * ψ j z) := by
      rw [pow_two, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    simp_rw [hsq] at hp
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (hInt i j).const_mul (w i * w j)))] at hp
    have hrow (i : I) : (∫ z : E × E, ∑ j : I, (w i * w j) * (ψ i z * ψ j z) ∂π) =
        ∑ j : I, (w i * w j) * D i j := by
      rw [integral_finsetSum _ (fun j _ => (hInt i j).const_mul _)]
      simp_rw [integral_const_mul]
      rfl
    simp_rw [hrow] at hp
    simp only [dotProduct, Matrix.mulVec, star_trivial]
    have he : (∑ i : I, w i * ∑ j : I, D i j * w j) =
        ∑ i : I, ∑ j : I, w i * w j * D i j := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [he]; exact hp
  have hblocks : D = Matrix.fromBlocks A C Cᵀ B := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        change (∫ z : E × E, z.1.ofLp i * z.1.ofLp j ∂π) = A i j
        rw [← centered_gaussian_coordinate_product hAP i j, ← hA,
          integral_map measurable_fst.aemeasurable (by fun_prop)]
      | inr j => rfl
    | inr i =>
      cases j with
      | inl j =>
        change D (Sum.inr i) (Sum.inl j) = D (Sum.inl j) (Sum.inr i)
        simp [D, mul_comm]
      | inr j =>
        change (∫ z : E × E, z.2.ofLp i * z.2.ofLp j ∂π) = B i j
        rw [← centered_gaussian_coordinate_product hBP i j, ← hB,
          integral_map measurable_snd.aemeasurable (by fun_prop)]
  refine ⟨C,hblocks ▸ hD,?_⟩
  have he (z : E × E) :
      ⟪z.1,z.2⟫ = ∑ i : Fin p, ψ (Sum.inl i) z * ψ (Sum.inr i) z := by
    change (∑ i : Fin p, z.2.ofLp i * z.1.ofLp i) = _
    simp only [ψ, jointCoordinate, Sum.elim_inl, Sum.elim_inr, mul_comm]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hInt (Sum.inl i) (Sum.inr i))]
  rfl



open Matrix
open scoped MatrixOrder

/-- A spectral polar contraction factors the rectangular map even when its square root has a kernel. -/
theorem polar_factor_of_contraction {p : ℕ} {M U H : Matrix (Fin p) (Fin p) ℝ}
    (hh : Hᵀ = H) (hsq : H*H = Mᵀ*M) (hopt : Mᵀ*U = H)
    (hc : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ*U).PosSemidef) :
    M = U*H := by
  have hopt' : Uᵀ * M = H := by
    simpa [Matrix.transpose_mul, hh] using congrArg Matrix.transpose hopt
  let N := M - U*H
  have hnon := Matrix.posSemidef_conjTranspose_mul_self N
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hnon
  have hneg := hc.conjTranspose_mul_mul_same H
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hh] at hneg
  have he : Nᵀ*N = -(H * (1 - Uᵀ*U) * H) := by
    dsimp [N]
    rw [Matrix.transpose_sub, Matrix.transpose_mul, hh]
    calc
      (Mᵀ - H * Uᵀ) * (M - U * H)
          = Mᵀ*M - (Mᵀ*U)*H - H*(Uᵀ*M) + H*(Uᵀ*U)*H := by noncomm_ring
      _ = _ := by rw [← hsq, hopt, hopt']; noncomm_ring
  have hzero : Nᵀ*N = 0 := le_antisymm
    (Matrix.le_iff.mpr (by simpa [he] using hneg)) hnon.nonneg
  have hn : N = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hzero)
  exact sub_eq_zero.mp hn

/-- In a fixed polar factorization, no other contraction improves the cross trace. -/
theorem contraction_cross_trace_le {p : ℕ} {M U K H Q : Matrix (Fin p) (Fin p) ℝ}
    (hh : Hᵀ = H) (hq : Qᵀ = Q) (hq2 : Q*Q = H) (hM : M = U*H)
    (hU : ((1 : Matrix (Fin p) (Fin p) ℝ) - Uᵀ*U).PosSemidef)
    (hK : ((1 : Matrix (Fin p) (Fin p) ℝ) - Kᵀ*K).PosSemidef) :
    (Mᵀ*K).trace ≤ H.trace := by
  let D := (1 : Matrix (Fin p) (Fin p) ℝ) + 1 - Uᵀ*K - Kᵀ*U
  have hG := Matrix.posSemidef_conjTranspose_mul_self (U-K)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub] at hG
  have hD : D.PosSemidef := by
    have hh := (hU.add hK).add hG
    convert hh using 1
    dsimp [D]
    noncomm_ring
  have hp := (hD.conjTranspose_mul_mul_same Q).trace_nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hq, Matrix.trace_mul_cycle, hq2] at hp
  have htr : (H * (Kᵀ * U)).trace = (H * (Uᵀ * K)).trace := by
    rw [← Matrix.trace_transpose (H * (Kᵀ * U)), Matrix.transpose_mul,
      Matrix.transpose_mul, hh]
    simp only [Matrix.transpose_transpose]
    exact Matrix.trace_mul_comm _ _
  dsimp [D] at hp
  simp only [mul_sub, mul_add, mul_one, Matrix.trace_sub, Matrix.trace_add, htr] at hp
  rw [hM, Matrix.transpose_mul, hh, Matrix.mul_assoc]
  linarith only [hp]



open Matrix

private theorem symmetric_pinv {p : ℕ} {H : Matrix (Fin p) (Fin p) ℝ}
    (hH : H.PosSemidef) :
    ∃ P : Matrix (Fin p) (Fin p) ℝ,
      Pᵀ = P ∧ P*H = H*P ∧ H*P*H = H ∧
      ((1 : Matrix (Fin p) (Fin p) ℝ) - H*P).PosSemidef := by
  classical
  let Q := hH.1.eigenvectorUnitary
  let a := Unitary.conjStarAlgAut ℝ (Matrix (Fin p) (Fin p) ℝ) Q
  let l := hH.1.eigenvalues
  let L := Matrix.diagonal l
  let V := Matrix.diagonal (fun i => (l i)⁻¹)
  have he : H = a L := by simpa [Q,a,L,l] using hH.1.spectral_theorem
  have hv : (a V)ᵀ = a V := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    change star (a V) = a V
    rw [← map_star]
    congr 1
    exact Matrix.isHermitian_diagonal _
  refine ⟨a V,hv,?_,?_,?_⟩
  · rw [he, ← map_mul, ← map_mul]
    simp only [L,V,Matrix.diagonal_mul_diagonal,mul_comm]
  · rw [he, ← map_mul, ← map_mul]
    congr 1
    dsimp [L,V]
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hi : l i = 0
    · simp [hi]
    · field_simp
  · have hm : ((1 : Matrix (Fin p) (Fin p) ℝ) - L*V).PosSemidef := by
      dsimp [L,V]
      rw [← Matrix.diagonal_one, Matrix.diagonal_mul_diagonal, Matrix.diagonal_sub,
        Matrix.posSemidef_diagonal_iff]
      intro i
      change 0 ≤ 1 - l i * (l i)⁻¹
      by_cases hi : l i = 0
      · simp [hi]
      · rw [mul_inv_cancel₀ hi, sub_self]
    have h := hm.mul_mul_conjTranspose_same (Q : Matrix (Fin p) (Fin p) ℝ)
    change (a ((1 : Matrix (Fin p) (Fin p) ℝ)-L*V)).PosSemidef at h
    simpa only [he, map_sub, map_one, map_mul] using h

private theorem psd_block_diagonal {p : ℕ}
    {A B : Matrix (Fin p) (Fin p) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.fromBlocks (by simp) hB.1)
  intro w
  rw [Matrix.fromBlocks_mulVec]
  simpa [dotProduct, Fintype.sum_sum_type, Function.comp_def, star_trivial] using
    add_nonneg (hA.dotProduct_mulVec_nonneg (w ∘ Sum.inl)) (hB.dotProduct_mulVec_nonneg (w ∘ Sum.inr))

private theorem cross_block_kills_right {p : ℕ} {A B C J : Matrix (Fin p) (Fin p) ℝ}
    (hD : (Matrix.fromBlocks A C Cᵀ B).PosSemidef) (hJ : B*J = 0) :
    C*J = 0 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let x : Fin p → ℝ := J *ᵥ Pi.single i 1
  let v : (Fin p ⊕ Fin p) → ℝ := Sum.elim 0 x
  have hBx : B *ᵥ x = 0 := by
    dsimp [x]
    rw [Matrix.mulVec_mulVec, hJ, Matrix.zero_mulVec]
  have hval : (Matrix.fromBlocks A C Cᵀ B) *ᵥ v = Sum.elim (C*ᵥx) 0 := by
    rw [Matrix.fromBlocks_mulVec]
    change Sum.elim (A*ᵥ(0 : Fin p → ℝ) + C*ᵥx) (Cᵀ*ᵥ(0 : Fin p → ℝ) + B*ᵥx) = _
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, hBx, zero_add]
  have hq : star v ⬝ᵥ ((Matrix.fromBlocks A C Cᵀ B) *ᵥ v) = 0 := by
    rw [hval]
    simp [dotProduct, Fintype.sum_sum_type, v, star_trivial]
  have h := (hD.dotProduct_mulVec_zero_iff v).mp hq
  rw [hval] at h
  have hx : C *ᵥ x = 0 := funext fun j => congrFun h (Sum.inl j)
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  exact hx

theorem psd_block_contraction_factor {p : ℕ} {R T C : Matrix (Fin p) (Fin p) ℝ}
    (hR : R.PosSemidef) (hT : T.PosSemidef)
    (hD : (Matrix.fromBlocks (R*R) C Cᵀ (T*T)).PosSemidef) :
    ∃ K : Matrix (Fin p) (Fin p) ℝ,
      ((1 : Matrix (Fin p) (Fin p) ℝ)-Kᵀ*K).PosSemidef ∧ C = R*K*T := by
  obtain ⟨P,hPs,hP,hRPR,hPr⟩ := symmetric_pinv hR
  obtain ⟨Q,hQs,hQ,hTQT,hQr⟩ := symmetric_pinv hT
  have hRs : Rᵀ = R := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hR.1.eq
  have hTs : Tᵀ = T := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hT.1.eq
  let K := P*C*Q
  have hRproj : R*R*(1-R*P) = 0 := by
    calc
      R*R*(1-R*P) = R*(R-R*(R*P)) := by noncomm_ring
      _ = R*(R-R*(P*R)) := by rw [hP]
      _ = 0 := by rw [← Matrix.mul_assoc R P R, hRPR, sub_self, mul_zero]
  have hTproj : T*T*(1-T*Q) = 0 := by
    calc
      T*T*(1-T*Q) = T*(T-T*(T*Q)) := by noncomm_ring
      _ = T*(T-T*(Q*T)) := by rw [hQ]
      _ = 0 := by rw [← Matrix.mul_assoc T Q T, hTQT, sub_self, mul_zero]
  have hzT := cross_block_kills_right hD hTproj
  have hleft : (Matrix.fromBlocks (T*T) Cᵀ C (R*R)).PosSemidef := by
    have hs := hD.submatrix (Equiv.sumComm (Fin p) (Fin p))
    simpa [Equiv.sumComm_apply, Matrix.fromBlocks_submatrix_sum_swap_sum_swap] using hs
  have hzR := cross_block_kills_right
    (show (Matrix.fromBlocks (T*T) Cᵀ (Cᵀ)ᵀ (R*R)).PosSemidef by simpa using hleft) hRproj
  have hzR' := congrArg Matrix.transpose hzR
  simp only [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_zero,
    Matrix.transpose_one, Matrix.transpose_transpose, hRs, hPs, hP] at hzR'
  have hRC : (R*P)*C = C := by
    rw [sub_mul, one_mul, sub_eq_zero] at hzR'
    exact hzR'.symm
  have hCT : C*(T*Q) = C := by
    rw [mul_sub, mul_one, sub_eq_zero] at hzT
    exact hzT.symm
  have hd₁ : P*(R*R)*P = R*P := by
    calc
      P*(R*R)*P = (P*R)*R*P := by noncomm_ring
      _ = (R*P)*R*P := by rw [hP]
      _ = R*P := by rw [hRPR]
  have hd₂ : Q*(T*T)*Q = T*Q := by
    calc
      Q*(T*T)*Q = (Q*T)*T*Q := by noncomm_ring
      _ = (T*Q)*T*Q := by rw [hQ]
      _ = T*Q := by rw [hTQT]
  have hd₁' : P*R*R*P = R*P := by
    calc
      P*R*R*P = P*(R*R)*P := by noncomm_ring
      _ = _ := hd₁
  have hd₂' : Q*T*T*Q = T*Q := by
    calc
      Q*T*T*Q = Q*(T*T)*Q := by noncomm_ring
      _ = _ := hd₂
  let W := Matrix.fromBlocks P (0 : Matrix (Fin p) (Fin p) ℝ) 0 Q
  have hc := hD.conjTranspose_mul_mul_same W
  have hc' : (Matrix.fromBlocks (R*P) K Kᵀ (T*Q)).PosSemidef := by
    simpa [W, K, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_mul,
      hPs, hQs, ← Matrix.mul_assoc, hd₁', hd₂'] using hc
  have hp := (psd_block_diagonal hPr hQr).add hc'
  rw [Matrix.fromBlocks_add, sub_add_cancel, sub_add_cancel, zero_add, zero_add] at hp
  let I : Matrix (Fin p) (Fin p) ℝ := 1
  letI : Invertible I := invertibleOne
  have hI : I.PosDef := Matrix.PosDef.one
  have hcon := (Matrix.PosDef.fromBlocks₁₁ K I hI).1
    (show (Matrix.fromBlocks I K Kᴴ I).PosSemidef by
      simpa [I, Matrix.conjTranspose_eq_transpose_of_trivial] using hp)
  refine ⟨K,by simpa [I, Matrix.conjTranspose_eq_transpose_of_trivial] using hcon,?_⟩
  dsimp [K]
  calc
    C = ((R*P)*C)*(T*Q) := by rw [hRC,hCT]
    _ = _ := by rw [← hQ]; noncomm_ring


open MeasureTheory ProbabilityTheory Matrix
open scoped MatrixOrder RealInnerProductSpace
open WassInvCov.Shrinkage WassersteinDRO.Gelbrich

private theorem platform_sqrt_spec {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : (psdSqrt A).PosSemidef ∧ psdSqrt A * psdSqrt A = A := by
  classical
  have hex : ∃ R : Matrix (Fin p) (Fin p) ℝ, R.PosSemidef ∧ R * R = A :=
    ⟨CFC.sqrt A, (CFC.sqrt_nonneg A).posSemidef, CFC.sqrt_mul_sqrt_self A hA.nonneg⟩
  rw [psdSqrt, dif_pos hex]
  exact hex.choose_spec

private theorem psd_transpose_real {p : ℕ} {A : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) : Aᵀ = A := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq

private theorem centered_gaussian_W2 {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    wassersteinDistance 2 (multivariateGaussian 0 A) (multivariateGaussian 0 B) =
      ENNReal.ofReal (WS A B) := by
  let R := psdSqrt A
  let T := psdSqrt B
  let M := R*T
  obtain ⟨hR,hR2⟩ := platform_sqrt_spec hA
  obtain ⟨hT,hT2⟩ := platform_sqrt_spec hB
  have hRs : Rᵀ = R := psd_transpose_real hR
  have hTs : Tᵀ = T := psd_transpose_real hT
  have hM : Mᵀ*M = T*A*T := by
    change (R*T)ᵀ*(R*T) = T*A*T
    rw [Matrix.transpose_mul, hRs, hTs]
    calc
      (T*R)*(R*T) = T*(R*R)*T := by simp only [Matrix.mul_assoc]
      _ = T*A*T := by rw [hR2]
  have hMPSD : (Mᵀ*M).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  let H := psdSqrt (T*A*T)
  obtain ⟨hH,hH2⟩ := platform_sqrt_spec (hM ▸ hMPSD)
  have hHs := psd_transpose_real hH
  have hHM : H*H = Mᵀ*M := hH2.trans hM.symm
  obtain ⟨U,hU,hopt⟩ := exists_polar_contraction hH hHM
  have hMfac := polar_factor_of_contraction hHs hHM hopt hU
  let Q := psdSqrt H
  obtain ⟨hQ,hQ2⟩ := platform_sqrt_spec hH
  have hQs := psd_transpose_real hQ
  apply gaussian_quadratic_dist_of_cross_optimum hA hB
  · intro π ha hb
    obtain ⟨C,hC,htr⟩ := gaussian_coupling_has_block hA hB ha hb
    rw [← hR2, ← hT2] at hC
    obtain ⟨K,hK,hCfac⟩ := psd_block_contraction_factor hR hT hC
    change (∫ z, ⟪z.1,z.2⟫ ∂π) ≤ H.trace
    rw [htr,hCfac,Matrix.trace_mul_cycle]
    have h := contraction_cross_trace_le hHs hQs hQ2 hMfac hU hK
    change (T*R*K).trace ≤ H.trace
    change ((R*T)ᵀ*K).trace ≤ H.trace at h
    rw [Matrix.transpose_mul,hRs,hTs] at h
    exact h
  · exact gaussian_block_attainment_of_contraction hRs hTs hR2 hT2 hU hopt

theorem solution {p : ℕ} (ρ : ℝ) (hρ : 0 < ρ)
    (Sh X : Matrix (Fin p) (Fin p) ℝ) (hSh : Sh.PosSemidef) (hX : X.PosDef) :
    worstCaseExp ρ Sh X =
      ⨆ (S : Matrix (Fin p) (Fin p) ℝ) (_ : S.PosSemidef ∧ WS S Sh ≤ ρ),
        ((WassMMSE.Sandwich.frob S X : ℝ) : EReal) :=
  covariance_sup_of_gaussian_distance ρ hρ.le Sh X (fun _ hS => centered_gaussian_W2 hS hSh)

#print axioms solution
