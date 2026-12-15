-- Prove2me | solution 1 for EquivMapsEnt.Detect.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:03:14.496455+00:00
-- url     : https://prove2.me/submissions/b56cd870-7faa-4c09-8e4f-5a4bb7d25ee5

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

theorem solution {n N : ℕ}
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ)
    (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [μ.IsMulLeftInvariant] [IsFiniteMeasure μ] (t : ℕ) :
    (∀ W : Matrix.unitaryGroup (Fin n) ℂ,
      Function.Surjective (regRep (N := N) μ W)) ∧
    (∀ (W₁ W₂ : Matrix.unitaryGroup (Fin n) ℂ) (ψ : LiftSpace n N μ),
      regRep (N := N) μ (W₁ * W₂) ψ =
        regRep (N := N) μ W₁ (regRep (N := N) μ W₂ ψ)) ∧
    (∀ (W : Matrix.unitaryGroup (Fin n) ℂ)
      (X : Matrix (Fin n) (Fin n) ℂ) (ψ χ : LiftSpace n N μ),
      liftForm φ μ ((W : Matrix (Fin n) (Fin n) ℂ) * X * star (W : Matrix (Fin n) (Fin n) ℂ))
        (regRep μ W ψ) (regRep μ W χ) = liftForm φ μ X ψ χ) ∧
    (IsTPositive t φ → IsTPositiveLift t φ μ) := by
  refine ⟨fun W ψ => ⟨regRep (N := N) μ W⁻¹ ψ, ?_⟩, regRep_mul' μ, liftForm_conj φ μ, tpos_lift φ μ t⟩
  rw [← regRep_mul', mul_inv_cancel, regRep_one']
