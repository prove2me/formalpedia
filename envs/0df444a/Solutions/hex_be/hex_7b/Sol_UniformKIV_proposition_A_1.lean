-- Prove2me | solution 1 for UniformKIV.proposition_A_1
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:45:55.916519+00:00
-- url     : https://prove2.me/submissions/75c02e79-d51f-43b9-8cf8-0d1653d8b503

import Mathlib
import Definitions.hex_8e.hex_a1.Def_UniformKIV_Spectral
import Definitions.hex_39.hex_8e.Def_UniformKIV_Gaussian
import Definitions.hex_cd.hex_87.Def_UniformKIV_Model
import Definitions.hex_cd.hex_48.Def_UniformKIV_Estimator
import Definitions.hex_aa.hex_d2.Def_UniformKIV_Rates

open scoped InnerProductSpace Matrix
open MeasureTheory UniformKIV ContinuousLinearMap

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

private lemma ridge_unit {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    IsUnit (A + r • 1) := by
  let L := A + r • (1 : E →L[ℝ] E)
  let B : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp L
  have hc : IsCoercive B := by
    refine ⟨r, hr, fun x => ?_⟩
    change r * ‖x‖ * ‖x‖ ≤ ⟪A x + r • x, x⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    linarith [ha.inner_nonneg_left x]
  have eq : (⇑L) = ⇑hc.continuousLinearEquivOfBilin := by
    funext x
    exact ext_inner_right ℝ fun y => (hc.continuousLinearEquivOfBilin_apply x y).symm
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  change Function.Bijective L
  rw [eq]
  exact hc.continuousLinearEquivOfBilin.bijective

private lemma inverse_apply {A : E →L[ℝ] E} (hu : IsUnit A) (x : E) :
    A (Ring.inverse A x) = x := by
  change (A * Ring.inverse A) x = x
  rw [Ring.mul_inverse_cancel _ hu, ContinuousLinearMap.one_apply]

private lemma ridge_positive {A : E →L[ℝ] E} (ha : A.IsPositive) {r : ℝ} (hr : 0 < r) :
    (Ring.inverse (A + r • 1)).IsPositive := by
  let B := A + r • (1 : E →L[ℝ] E)
  let R := Ring.inverse B
  have hb : B.IsPositive := ha.add (isPositive_one.smul_of_nonneg hr.le)
  have he : ∀ x, B (R x) = x := inverse_apply (ridge_unit ha hr)
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    have e : ⟪B (R x), R y⟫_ℝ = ⟪R x, B (R y)⟫_ℝ := hb.isSymmetric _ _
    rw [he, he] at e
    exact e.symm
  · intro x
    have e := hb.inner_nonneg_right (R x)
    rw [he] at e
    exact e

variable {n : ℕ}

private noncomputable def synth (f : Fin n → E) : (Fin n → ℝ) →ₗ[ℝ] E where
  toFun v := ∑ i, v i • f i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

private lemma synth_inner (f : Fin n → E) (v : Fin n → ℝ) (x : E) :
    ⟪x, synth f v⟫_ℝ = (fun i => ⟪x, f i⟫_ℝ) ⬝ᵥ v := by
  change ⟪x, ∑ i, v i • f i⟫_ℝ = _
  rw [inner_sum]
  simp only [real_inner_smul_right, dotProduct, mul_comm]

private lemma dual_solve (hn : 0 < n) {A : E →L[ℝ] E} (ha : A.IsPositive)
    {r : ℝ} (hr : 0 < r) (f : Fin n → E) (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : ∀ u v, synth f u = synth f v → Q *ᵥ u = Q *ᵥ v)
    (hA : ∀ v, A (synth f v) = (n : ℝ)⁻¹ • synth f (Q *ᵥ v)) (v : Fin n → ℝ) :
    Ring.inverse (A + r • 1) ((n : ℝ)⁻¹ • synth f v) =
      synth f ((Q + ((n : ℝ) * r) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ v) := by
  let B := Q + ((n : ℝ) * r) • (1 : Matrix (Fin n) (Fin n) ℝ)
  let L := A + r • (1 : E →L[ℝ] E)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hl : Function.Injective L := (ContinuousLinearMap.isUnit_iff_bijective.mp
    (ridge_unit ha hr)).1
  have intertwine (u : Fin n → ℝ) : L (synth f u) = (n : ℝ)⁻¹ • synth f (B *ᵥ u) := by
    change A (synth f u) + r • synth f u = _
    rw [hA, show B = _ from rfl, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      map_add, map_smul, smul_add, smul_smul, inv_mul_cancel_left₀ hn']
  have hb : IsUnit B := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro u v huv
    have hs : synth f u = synth f v := hl (by rw [intertwine, intertwine, huv])
    unfold B at huv
    rw [Matrix.add_mulVec, Matrix.add_mulVec, hQ u v hs, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at huv
    exact (smul_right_inj (mul_ne_zero hn' hr.ne')).mp (add_left_cancel huv)
  apply hl
  rw [inverse_apply (ridge_unit ha hr), intertwine, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hb), Matrix.one_mulVec]

end Operators

section Sample

variable {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) {n : ℕ} (D : Fin n → 𝒵 × 𝒳 × ℝ)

private lemma sz_pos : (SzHat M n D).IsPositive := by
  apply IsPositive.smul_of_nonneg _ (by positivity)
  apply isPositive_sum
  intro i _
  let z := M.ϕ (D i).1
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  constructor
  · intro x y
    change ⟪⟪z, x⟫_ℝ • z, y⟫_ℝ = ⟪x, ⟪z, y⟫_ℝ • z⟫_ℝ
    rw [real_inner_smul_right, real_inner_smul_left, real_inner_comm x z, mul_comm]
  · intro x
    change 0 ≤ ⟪⟪z, x⟫_ℝ • z, x⟫_ℝ
    rw [real_inner_smul_left]
    exact mul_self_nonneg _

private lemma sh_apply (x : Hx) : SHat M n D x =
    (n : ℝ)⁻¹ • synth (fun i => M.ϕ (D i).1) (fun i => ⟪M.ψ (D i).2.1, x⟫_ℝ) := by
  rw [SHat, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
  rfl

private lemma star_apply (z : Hz) : SHatStar M n D z =
    (n : ℝ)⁻¹ • synth (fun i => M.ψ (D i).2.1) (fun i => ⟪M.ϕ (D i).1, z⟫_ℝ) := by
  apply ext_inner_right ℝ
  intro x
  rw [SHatStar, adjoint_inner_left, sh_apply, real_inner_smul_right, real_inner_smul_left,
    real_inner_comm x, synth_inner, synth_inner]
  simp only [dotProduct, real_inner_comm, mul_comm]

private lemma rz_values (hn : 0 < n) {μ : ℝ} (hμ : 0 < μ) (v : Fin n → ℝ) :
    (fun i => ⟪M.ϕ (D i).1, RzHat M n D μ
      ((n : ℝ)⁻¹ • synth (fun j => M.ϕ (D j).1) v)⟫_ℝ) = Kmat M n D μ *ᵥ v := by
  let Z := fun i => M.ϕ (D i).1
  have gram (u : Fin n → ℝ) : KZZ M n D *ᵥ u = fun i => ⟪Z i, synth Z u⟫_ℝ := by
    funext i
    rw [synth_inner]
    rfl
  have ha (u : Fin n → ℝ) : SzHat M n D (synth Z u) =
      (n : ℝ)⁻¹ • synth Z (KZZ M n D *ᵥ u) := by
    rw [gram, SzHat, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]
    rfl
  have he := dual_solve hn (sz_pos M D) hμ Z (KZZ M n D)
    (fun u w hw => by rw [gram, gram, hw]) ha v
  change (fun i => ⟪Z i, Ring.inverse (SzHat M n D + μ • 1) ((n : ℝ)⁻¹ • synth Z v)⟫_ℝ) = _
  rw [he, Kmat, ← Matrix.mulVec_mulVec, gram]

private lemma tx_solve (hn : 0 < n) {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (v : Fin n → ℝ) :
    TmlHatInv M n D μ lam ((n : ℝ)⁻¹ • synth (fun i => M.ψ (D i).2.1) v) =
      synth (fun i => M.ψ (D i).2.1)
        ((Kmat M n D μ * KXX M n D + ((n : ℝ) * lam) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ *ᵥ v) := by
  let X := fun i => M.ψ (D i).2.1
  have gram (u : Fin n → ℝ) : KXX M n D *ᵥ u = fun i => ⟪X i, synth X u⟫_ℝ := by
    funext i
    rw [synth_inner]
    rfl
  have ht : (TmuHat M n D μ).IsPositive :=
    (ridge_positive (sz_pos M D) hμ).adjoint_conj (SHat M n D)
  apply dual_solve hn ht hlam
  · intro u w hw
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gram, gram, hw]
  · intro u
    change SHatStar M n D (RzHat M n D μ (SHat M n D (synth X u))) = _
    rw [sh_apply, star_apply, rz_values M D hn hμ, ← Matrix.mulVec_mulVec, gram]

end Sample

private lemma antisym_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (v : Fin n → E) (hm : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j, (hm i j / Real.sqrt 2) • (v i - v j)) = ∑ i, cvec hm i • v i := by
  simp only [smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (hm i j / Real.sqrt 2) • v j),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_smul, ← Finset.sum_smul, ← sub_smul]
  congr 1
  simp only [cvec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.sub_apply, Matrix.of_apply, Matrix.transpose_apply, mul_one,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

theorem solution {𝒵 𝒳 Hx Hz : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒳]
    [NormedAddCommGroup Hx] [InnerProductSpace ℝ Hx] [CompleteSpace Hx]
    [TopologicalSpace.SeparableSpace Hx] [MeasurableSpace Hx] [BorelSpace Hx]
    [NormedAddCommGroup Hz] [InnerProductSpace ℝ Hz] [CompleteSpace Hz]
    [TopologicalSpace.SeparableSpace Hz] [MeasurableSpace Hz] [BorelSpace Hz]
    (M : KIVModel 𝒵 𝒳 Hx Hz) (n : ℕ) (hn : 0 < n) (D : Fin n → 𝒵 × 𝒳 × ℝ)
    (μ lam : ℝ) (hμ : 0 < μ) (hlam : 0 < lam) :
    ∀ (hm : Fin n → Fin n → ℝ) (x : 𝒳),
      ⟪bootB M n D μ lam hm, M.ψ x⟫_ℝ = propA1Form M n D μ lam hm x := by
  intro hm x
  let X := fun i => M.ψ (D i).2.1
  let Z := fun i => M.ϕ (D i).1
  let K := Kmat M n D μ
  let e := residHat M n D μ lam
  let c := cvec hm
  let W := (SHatStar M n D) ∘L (RzHat M n D μ)
  let g := RzHat M n D μ (EnResPhi M n D μ lam)
  have hz (i : Fin n) : ⟪Z i, g⟫_ℝ = (K *ᵥ e) i :=
    congrFun (rz_values M D hn hμ e) i
  have hw (v : Fin n → ℝ) : W (synth Z v) = synth X (K *ᵥ v) := by
    have he : W ((n : ℝ)⁻¹ • synth Z v) = (n : ℝ)⁻¹ • synth X (K *ᵥ v) := by
      change SHatStar M n D (RzHat M n D μ ((n : ℝ)⁻¹ • synth (fun i => M.ϕ (D i).1) v)) = _
      rw [star_apply, rz_values M D hn hμ]
    rw [map_smul] at he
    exact (smul_right_inj (by positivity : (n : ℝ)⁻¹ ≠ 0)).mp he
  have hV (i : Fin n) : Vhat M n D μ lam i = TmlHatInv M n D μ lam
      (W (e i • Z i) + (K *ᵥ e) i • X i - W ((K *ᵥ e) i • Z i)) := by
    rw [← hz]
    rfl
  have weighted (v : Fin n → ℝ) (f : Fin n → Hz) :
      (∑ i, c i • W (v i • f i)) = W (synth f (Matrix.diagonal v *ᵥ c)) := by
    change _ = W (∑ i, (Matrix.diagonal v *ᵥ c) i • f i)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul, smul_smul, Matrix.mulVec_diagonal, mul_comm]
  have hX : (∑ i, c i • (K *ᵥ e) i • X i) = synth X (Matrix.diagonal (K *ᵥ e) *ᵥ c) := by
    change _ = ∑ i, (Matrix.diagonal (K *ᵥ e) *ᵥ c) i • X i
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, Matrix.mulVec_diagonal, mul_comm]
  have hB : (∑ i, c i • Vhat M n D μ lam i) =
      TmlHatInv M n D μ lam (synth X (Dmat M n D μ lam *ᵥ c)) := by
    simp only [hV, ← map_smul (TmlHatInv M n D μ lam), ← map_sum (TmlHatInv M n D μ lam)]
    congr 1
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [weighted, weighted, hX, hw, hw]
    unfold Dmat
    rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec, map_add, map_sub, ← add_sub_assoc]
  rw [bootB, antisym_sum, hB, ← map_smul]
  rw [tx_solve M D hn hμ hlam, real_inner_comm, synth_inner]
  rfl
