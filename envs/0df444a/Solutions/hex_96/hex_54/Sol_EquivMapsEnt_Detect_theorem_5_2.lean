-- Prove2me | solution 1 for EquivMapsEnt.Detect.theorem_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:09:23.750034+00:00
-- url     : https://prove2.me/submissions/cb0aad35-e161-4eba-a1cf-c7f47abeb1b8

import Definitions.hex_b7.hex_f7.Def_EquivMapsEnt_Detect_Lift

namespace EquivMapsEnt.Detect

open MeasureTheory
open scoped Matrix ComplexOrder

section aux
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))

theorem regRep_ae [μ.IsMulLeftInvariant] (W : Matrix.unitaryGroup (Fin n) ℂ) (ψ : LiftSpace n N μ) :
    (regRep (N := N) μ W ψ : _ → _) =ᵐ[μ] fun U => ψ (W⁻¹ * U) := by
  unfold regRep
  exact Lp.coeFn_compMeasurePreserving ψ _

theorem regRep_mul' [μ.IsMulLeftInvariant] (W₁ W₂ : Matrix.unitaryGroup (Fin n) ℂ) (ψ : LiftSpace n N μ) :
    regRep (N := N) μ (W₁ * W₂) ψ = regRep (N := N) μ W₁ (regRep (N := N) μ W₂ ψ) := by
  apply Lp.ext
  have h1 := regRep_ae μ (N := N) (W₁ * W₂) ψ
  have h2 := regRep_ae μ (N := N) W₁ (regRep (N := N) μ W₂ ψ)
  have h3 := regRep_ae μ (N := N) W₂ ψ
  have h4 : (fun U => (regRep (N := N) μ W₂ ψ : _ → _) (W₁⁻¹ * U)) =ᵐ[μ] fun U => ψ (W₂⁻¹ * (W₁⁻¹ * U)) :=
    (measurePreserving_mul_left μ W₁⁻¹).quasiMeasurePreserving.ae_eq_comp h3
  filter_upwards [h1, h2, h4] with U a b c
  rw [a, b, c, mul_inv_rev, mul_assoc]

theorem regRep_one' [μ.IsMulLeftInvariant] (ψ : LiftSpace n N μ) :
    regRep (N := N) μ 1 ψ = ψ := by
  apply Lp.ext
  filter_upwards [regRep_ae μ (N := N) 1 ψ] with U a
  rw [a]; simp

end aux

section aux
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)

open scoped Matrix.Norms.L2Operator in
theorem exists_bound (X : Matrix (Fin n) (Fin n) ℂ) :
    ∃ C : ℝ, ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin N)),
      ‖(φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin v‖ ≤ C * ‖v‖ := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨0, fun U v => ?_⟩
    have : star (U : Matrix (Fin 0) (Fin 0) ℂ) * X * (U : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
    rw [this, map_zero]; simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨‖LinearMap.toContinuousLinearMap φ‖ * ‖X‖, fun U v => ?_⟩
  set M := φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ)) with hM
  have h1 : ‖M.toEuclideanLin v‖ ≤ ‖M‖ * ‖v‖ := by
    have := (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ) M).le_opNorm v
    rw [Matrix.l2_opNorm_def]
    exact this
  have h2 : ‖M‖ ≤ ‖LinearMap.toContinuousLinearMap φ‖ * ‖star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ)‖ :=
    (LinearMap.toContinuousLinearMap φ).le_opNorm _
  have hU : ‖(U : Matrix (Fin n) (Fin n) ℂ)‖ = 1 := CStarRing.norm_of_mem_unitary U.2
  have h3 : ‖star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ)‖ ≤ ‖X‖ := by
    calc _ ≤ ‖star (U : Matrix (Fin n) (Fin n) ℂ) * X‖ * ‖(U : Matrix (Fin n) (Fin n) ℂ)‖ := norm_mul_le _ _
      _ ≤ ‖star (U : Matrix (Fin n) (Fin n) ℂ)‖ * ‖X‖ * ‖(U : Matrix (Fin n) (Fin n) ℂ)‖ := by gcongr; exact norm_mul_le _ _
      _ = ‖X‖ := by rw [norm_star, hU]; ring
  calc _ ≤ ‖M‖ * ‖v‖ := h1
    _ ≤ (‖LinearMap.toContinuousLinearMap φ‖ * ‖X‖) * ‖v‖ := by
        gcongr
        exact h2.trans (by gcongr)

theorem form_integrable (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure μ]
    (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ) :
    Integrable (fun U => inner ℂ (ψ.1 U)
      ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        (χ.1 U))) μ := by
  obtain ⟨C, hC⟩ := exists_bound φ X
  have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ =>
      Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)
        (φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ))) := by
    have h1 : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ =>
        φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ)) := by
      apply (LinearMap.continuous_of_finiteDimensional φ).comp
      have hu : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ => (U : Matrix (Fin n) (Fin n) ℂ) :=
        continuous_subtype_val
      exact ((hu.star).mul continuous_const).mul hu
    exact (LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv.toLinearMap).comp h1
  have hm : AEStronglyMeasurable (fun U => inner ℂ (ψ.1 U)
      ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        (χ.1 U))) μ := by
    refine (Lp.aestronglyMeasurable ψ).inner ?_
    exact Continuous.comp_aestronglyMeasurable₂
      (g := fun (T : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) v => T v)
      (by fun_prop) hcont.aestronglyMeasurable (Lp.aestronglyMeasurable χ)
  have hint : Integrable (fun U => ‖ψ.1 U‖ * ‖χ.1 U‖) μ :=
    MemLp.integrable_mul (Lp.memLp ψ).norm (Lp.memLp χ).norm
  refine (hint.const_mul |C|).mono' hm (Filter.Eventually.of_forall fun U => ?_)
  calc _ ≤ ‖ψ.1 U‖ * ‖(φ (star (U : Matrix (Fin n) (Fin n) ℂ) * X * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin (χ.1 U)‖ := norm_inner_le_norm _ _
    _ ≤ ‖ψ.1 U‖ * (C * ‖χ.1 U‖) := by gcongr; exact hC U _
    _ ≤ |C| * (‖ψ.1 U‖ * ‖χ.1 U‖) := by
        have := le_abs_self C
        nlinarith [norm_nonneg (ψ.1 U), norm_nonneg (χ.1 U), mul_nonneg (norm_nonneg (ψ.1 U)) (norm_nonneg (χ.1 U))]

end aux

section aux
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)

theorem sum_inner_eq {t : ℕ} (M : Matrix (Fin t × Fin N) (Fin t × Fin N) ℂ)
    (v : Fin t → EuclideanSpace ℂ (Fin N)) :
    star (fun p : Fin t × Fin N => v p.1 p.2) ⬝ᵥ (M *ᵥ (fun p : Fin t × Fin N => v p.1 p.2)) =
      ∑ i, ∑ j, inner ℂ (v i)
        ((Matrix.of fun k l => M (i, k) (j, l)).toEuclideanLin (v j)) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, Matrix.toEuclideanLin_apply,
    PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => by ring

theorem block_conj {t : ℕ} (X : Matrix (Fin t × Fin n) (Fin t × Fin n) ℂ)
    (U : Matrix (Fin n) (Fin n) ℂ) (i j : Fin t) :
    block ((Matrix.of fun p q : Fin t × Fin n => if p.1 = q.1 then U p.2 q.2 else 0)ᴴ * X *
      (Matrix.of fun p q : Fin t × Fin n => if p.1 = q.1 then U p.2 q.2 else 0)) i j =
    star U * block X i j * U := by
  ext k l
  simp only [block, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    Matrix.star_apply]
  simp [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [apply_ite, ite_mul, mul_ite, Finset.sum_ite_eq']

theorem pointwise_nonneg {t : ℕ} (hφ : IsTPositive t φ) (X : Matrix (Fin t × Fin n) (Fin t × Fin n) ℂ)
    (hX : X.PosSemidef) (U : Matrix (Fin n) (Fin n) ℂ) (v : Fin t → EuclideanSpace ℂ (Fin N)) :
    0 ≤ ∑ i, ∑ j, inner ℂ (v i) ((φ (star U * block X i j * U)).toEuclideanLin (v j)) := by
  set D : Matrix (Fin t × Fin n) (Fin t × Fin n) ℂ :=
    Matrix.of fun p q : Fin t × Fin n => if p.1 = q.1 then U p.2 q.2 else 0 with hD
  have hY : (Dᴴ * X * D).PosSemidef := hX.conjTranspose_mul_mul_same D
  have h := (hφ _ hY).dotProduct_mulVec_nonneg (fun p : Fin t × Fin N => v p.1 p.2)
  rw [sum_inner_eq] at h
  convert h using 4 with i _ j _
  have := block_conj X U i j
  simp only [QAlgorithms.idTensorSuperop]
  rw [← this]
  rfl

end aux


theorem herm_of_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : ∀ x : ι → ℂ, 0 ≤ star x ⬝ᵥ (M *ᵥ x)) : M.IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymmetric, LinearMap.isSymmetric_iff_inner_map_self_real]
  intro v
  have := h v.ofLp
  have e : inner ℂ v (M.toEuclideanLin v) = star v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
    simp [dotProduct, PiLp.inner_apply, Matrix.toEuclideanLin_apply, mul_comm]
  rw [inner_conj_symm, ← inner_conj_symm (𝕜 := ℂ) (M.toEuclideanLin v) v, e]
  exact (Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp this).2.symm).symm

theorem nonneg_of_setIntegral {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [μ.IsOpenPosMeasure] (f : G → ℝ) (hc : Continuous f) (hi : Integrable f μ)
    (h : ∀ S, MeasurableSet S → 0 ≤ ∫ x in S, f x ∂μ) : ∀ x, 0 ≤ f x := by
  intro x0
  by_contra hneg
  have hneg := not_le.mp hneg
  set S : Set G := f ⁻¹' Set.Iio 0 with hS
  have hSo : IsOpen S := isOpen_Iio.preimage hc
  have hSne : S.Nonempty := ⟨x0, hneg⟩
  have hpos : 0 < μ S := hSo.measure_pos μ hSne
  have h1 := h S hSo.measurableSet
  have h2 : 0 < ∫ x in S, (-f) x ∂μ := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support (-f) ∩ S = S := by
        ext y
        simp only [Set.mem_inter_iff, Function.mem_support, Pi.neg_apply, ne_eq, neg_eq_zero, hS,
          Set.mem_preimage, Set.mem_Iio]
        constructor
        · exact fun h => h.2
        · intro hy; exact ⟨hy.ne, hy⟩
      rw [this]; exact hpos
    · filter_upwards [ae_restrict_mem hSo.measurableSet] with y hy
      simp only [hS, Set.mem_preimage, Set.mem_Iio] at hy
      simp only [Pi.zero_apply, Pi.neg_apply]; linarith
    · exact hi.neg.integrableOn
  have : ∫ x in S, (-f) x ∂μ = - ∫ x in S, f x ∂μ := integral_neg _
  linarith

section t52
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure μ]

theorem ind_form (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (v : Fin m → EuclideanSpace ℂ (Fin N))
    (S : Set (Matrix.unitaryGroup (Fin n) ℂ)) (hS : MeasurableSet S) :
    Integrable (S.indicator (fun U : Matrix.unitaryGroup (Fin n) ℂ => ∑ i, ∑ j, inner ℂ (v i)
          ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block ρ i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin (v j)))) μ ∧
    ∃ ξ : Fin m → LiftSpace n N μ,
      ∑ i, ∑ j, liftForm φ μ (block ρ i j) (ξ i) (ξ j) =
        ∫ U in S, ∑ i, ∑ j, inner ℂ (v i)
          ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block ρ i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin (v j)) ∂μ := by
  have hfin : μ S ≠ ⊤ := measure_ne_top μ S
  set F : Fin m → Fin m → Matrix.unitaryGroup (Fin n) ℂ → ℂ := fun i j U => inner ℂ (v i)
          ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block ρ i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin (v j)) with hF
  have h1 : ∀ i j, liftForm φ μ (block ρ i j) (indicatorConstLp 2 hS hfin (v i)) (indicatorConstLp 2 hS hfin (v j))
      = ∫ U, S.indicator (F i j) U ∂μ := by
    intro i j
    unfold liftForm
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hfin) (c := v i),
      indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hfin) (c := v j)] with U h1 h2
    have h1' : (indicatorConstLp 2 hS hfin (v i)).1 U = S.indicator (fun _ => v i) U := h1
    have h2' : (indicatorConstLp 2 hS hfin (v j)).1 U = S.indicator (fun _ => v j) U := h2
    rw [h1', h2']
    by_cases hU : U ∈ S <;> simp [hU, hF]
  have h2 : ∀ i j, Integrable (S.indicator (F i j)) μ := by
    intro i j
    have := form_integrable φ μ (block ρ i j) (indicatorConstLp 2 hS hfin (v i)) (indicatorConstLp 2 hS hfin (v j))
    refine this.congr ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hfin) (c := v i),
      indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hfin) (c := v j)] with U h1 h2
    have h1' : (indicatorConstLp 2 hS hfin (v i)).1 U = S.indicator (fun _ => v i) U := h1
    have h2' : (indicatorConstLp 2 hS hfin (v j)).1 U = S.indicator (fun _ => v j) U := h2
    rw [h1', h2']
    by_cases hU : U ∈ S <;> simp [hU, hF]
  have e : S.indicator (fun U => ∑ i, ∑ j, inner ℂ (v i)
          ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block ρ i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin (v j)))
      = fun U => ∑ i, ∑ j, S.indicator (F i j) U := by
    funext U
    by_cases hU : U ∈ S <;> simp [hU, hF]
  refine ⟨?_, fun i => indicatorConstLp 2 hS hfin (v i), ?_⟩
  · rw [e]; exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => h2 i j))
  simp_rw [h1]
  rw [← integral_indicator hS]
  rw [e, integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => h2 i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finset_sum _ (fun j _ => h2 i j)]

end t52

section t52b
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsFiniteMeasure μ]

theorem cont_g (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (v : Fin m → EuclideanSpace ℂ (Fin N)) :
    Continuous (fun U : Matrix.unitaryGroup (Fin n) ℂ => ∑ i, ∑ j, inner ℂ (v i)
          ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block ρ i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin (v j))) := by
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  have h1 : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ =>
        φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block ρ i j * (U : Matrix (Fin n) (Fin n) ℂ)) := by
    apply (LinearMap.continuous_of_finiteDimensional φ).comp
    have hu : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ => (U : Matrix (Fin n) (Fin n) ℂ) :=
      continuous_subtype_val
    exact ((hu.star).mul continuous_const).mul hu
  refine continuous_const.inner ?_
  simp only [Matrix.toEuclideanLin_apply]
  exact (PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec continuous_const)

theorem detect_sub [μ.IsOpenPosMeasure] (m : ℕ) (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (hρ : ρ ∈ detectionSetLift m φ μ) : ρ ∈ detectionSet m φ := by
  refine ⟨hρ.1, ?_⟩
  have quad : ∀ w : Fin m × Fin N → ℂ, 0 ≤ star w ⬝ᵥ (QAlgorithms.idTensorSuperop (R := Fin m) (⇑φ) ρ *ᵥ w) := by
    intro w
    set v : Fin m → EuclideanSpace ℂ (Fin N) := fun i => WithLp.toLp 2 (fun k => w (i, k)) with hv
    have hw : w = fun p : Fin m × Fin N => v p.1 p.2 := rfl
    rw [hw, sum_inner_eq]
    set g : Matrix.unitaryGroup (Fin n) ℂ → ℂ := fun U => ∑ i, ∑ j, inner ℂ (v i)
          ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block ρ i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin (v j)) with hg
    have hg1 : g 1 = ∑ i, ∑ j, inner ℂ (v i)
        ((Matrix.of fun k l => QAlgorithms.idTensorSuperop (R := Fin m) (⇑φ) ρ (i, k) (j, l)).toEuclideanLin (v j)) := by
      simp only [hg]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      congr 3
      have e1 : star ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * block ρ i j *
          ((1 : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = block ρ i j := by simp
      rw [e1]
      ext k l
      rfl
    rw [← hg1]
    have hcont := cont_g φ m ρ v
    have hint : Integrable g μ := by
      have := (ind_form φ μ m ρ v Set.univ MeasurableSet.univ).1
      simpa using this
    have hset : ∀ S, MeasurableSet S → 0 ≤ ∫ U in S, g U ∂μ := by
      intro S hS
      obtain ⟨-, ξ, hξ⟩ := ind_form φ μ m ρ v S hS
      have := hρ.2 ξ
      rw [hξ] at this
      exact this
    have hre : ∀ S, MeasurableSet S → 0 ≤ ∫ U in S, (g U).re ∂μ := by
      intro S hS
      have h := hset S hS
      rw [Complex.nonneg_iff] at h
      have : ∫ U in S, (g U).re ∂μ = (∫ U in S, g U ∂μ).re := by
        have := integral_re (𝕜 := ℂ) (hint.integrableOn (s := S))
        simpa using this
      rw [this]; exact h.1
    have him : ∀ S, MeasurableSet S → (∫ U in S, (g U).im ∂μ) = 0 := by
      intro S hS
      have h := hset S hS
      rw [Complex.nonneg_iff] at h
      have : ∫ U in S, (g U).im ∂μ = (∫ U in S, g U ∂μ).im := by
        have := integral_im (𝕜 := ℂ) (hint.integrableOn (s := S))
        simpa using this
      rw [this]; exact h.2.symm
    have h1 := nonneg_of_setIntegral μ (fun U => (g U).re) (Complex.continuous_re.comp hcont)
      (hint.re) hre 1
    have h2 := nonneg_of_setIntegral μ (fun U => (g U).im) (Complex.continuous_im.comp hcont)
      (hint.im) (fun S hS => (him S hS).symm.le) 1
    have h3 := nonneg_of_setIntegral μ (fun U => -(g U).im) ((Complex.continuous_im.comp hcont).neg)
      (hint.im.neg) (fun S hS => by rw [integral_neg, him S hS]; simp) 1
    rw [Complex.nonneg_iff]
    refine ⟨h1, ?_⟩
    linarith
  exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm_of_quad _ quad) quad

end t52b


section lem
variable {n N : ℕ} (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))

theorem liftForm_conj [μ.IsMulLeftInvariant] (W : Matrix.unitaryGroup (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ) :
    liftForm φ μ ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ))
        (regRep μ W ψ) (regRep μ W χ) = liftForm φ μ X ψ χ := by
  unfold liftForm
  have h : (∫ U, inner ℂ ((regRep μ W ψ).1 U)
      ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        ((regRep μ W χ).1 U)) ∂μ) =
      ∫ U, (fun V : Matrix.unitaryGroup (Fin n) ℂ => inner ℂ (ψ.1 V)
      ((φ (star (V : Matrix (Fin n) (Fin n) ℂ) * X * (V : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        (χ.1 V))) (W⁻¹ * U) ∂μ := by
    apply integral_congr_ae
    filter_upwards [regRep_ae μ W ψ, regRep_ae μ W χ] with U h1 h2
    have e : star (U : Matrix (Fin n) (Fin n) ℂ) * ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ)) * (U : Matrix (Fin n) (Fin n) ℂ)
        = star ((W⁻¹ * U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) * X * ((W⁻¹ * U : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
      simp [Matrix.mul_assoc]
    show _ = _
    rw [e]
    have h1' : (regRep μ W ψ).1 U = ψ.1 (W⁻¹ * U) := h1
    have h2' : (regRep μ W χ).1 U = χ.1 (W⁻¹ * U) := h2
    rw [h1', h2']
  rw [h]
  exact integral_mul_left_eq_self (fun V : Matrix.unitaryGroup (Fin n) ℂ => inner ℂ (ψ.1 V)
      ((φ (star (V : Matrix (Fin n) (Fin n) ℂ) * X * (V : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        (χ.1 V))) W⁻¹

theorem tpos_lift [IsFiniteMeasure μ] (t : ℕ) (hφ : IsTPositive t φ) : IsTPositiveLift t φ μ := by
  intro X hX ξ
  unfold liftForm
  have hint : ∀ i j, Integrable (fun U => inner ℂ ((ξ i).1 U)
      ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block X i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        ((ξ j).1 U))) μ := fun i j => form_integrable φ μ (block X i j) (ξ i) (ξ j)
  have e : ∑ i, ∑ j, ∫ U, inner ℂ ((ξ i).1 U)
      ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block X i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        ((ξ j).1 U)) ∂μ = ∫ U, ∑ i, ∑ j, inner ℂ ((ξ i).1 U)
      ((φ (star (U : Matrix (Fin n) (Fin n) ℂ) * block X i j * (U : Matrix (Fin n) (Fin n) ℂ))).toEuclideanLin
        ((ξ j).1 U)) ∂μ := by
    rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
    exact Finset.sum_congr rfl (fun i _ => (integral_finset_sum _ (fun j _ => hint i j)).symm)
  rw [e]
  exact integral_nonneg (fun U => pointwise_nonneg φ hφ X hX U (fun i => (ξ i).1 U))

end lem

end EquivMapsEnt.Detect

open EquivMapsEnt.Detect
open MeasureTheory
open scoped Matrix ComplexOrder

theorem solution (m t : ℕ) {n N : ℕ}
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (hφ : IsTPositive t φ)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] :
    (∀ W : Matrix.unitaryGroup (Fin n) ℂ,
      Function.Surjective (regRep (N := N) μ W)) ∧
    (∀ (W : Matrix.unitaryGroup (Fin n) ℂ)
      (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ),
      liftForm φ μ ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ))
        (regRep μ W ψ) (regRep μ W χ) = liftForm φ μ X ψ χ) ∧
    IsTPositiveLift t φ μ ∧
    detectionSetLift m φ μ ⊆ detectionSet m φ := by
  refine ⟨fun W ψ => ⟨regRep (N := N) μ W⁻¹ ψ, ?_⟩, liftForm_conj φ μ, tpos_lift φ μ t hφ,
    fun ρ hρ => detect_sub φ μ m ρ hρ⟩
  rw [← regRep_mul', mul_inv_cancel, regRep_one']
