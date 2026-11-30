-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxe.swapLaws_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T10:27:22.171833+00:00
-- url     : https://prove2.me/submissions/536496c7-b92b-4817-97b1-c1b444c044d8

import Definitions.hex_72.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffOnMatrixIff
import Definitions.hex_1c.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_ContDiffConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Kronecker
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxe
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {n : ℕ}
section AuxCD
variable {m : Type} [Fintype m] [DecidableEq m]


theorem cd_entry_aux (i j : m) : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x i j) := by
  have h1 : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x i) := contDiff_apply ℝ (m → ℂ) i
  exact (contDiff_apply ℝ ℂ j).comp h1

theorem cd_det_aux : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x.det) := by
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun σ _ => ?_
  have : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => ∏ i, x (σ i) i) :=
    contDiff_prod fun i _ => cd_entry_aux _ _
  simpa [Units.smul_def] using this.const_smul ((Equiv.Perm.sign σ : ℤ) : ℂ)

theorem cd_adj_aux : ContDiff ℝ ∞ (fun x : Matrix m m ℂ => x.adjugate) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [Matrix.adjugate_apply]
  refine cd_det_aux.comp ?_
  refine contDiff_pi.2 fun a => contDiff_pi.2 fun b => ?_
  by_cases ha : a = j
  · subst ha; simp only [Matrix.updateRow_self]; exact contDiff_const
  · simp only [Matrix.updateRow_ne ha]; exact cd_entry_aux a b

theorem cd_inv_aux : ContDiffOn ℝ ∞ (fun x : Matrix m m ℂ => x⁻¹) {x | x.det ≠ 0} := by
  have h : ∀ x : Matrix m m ℂ, x⁻¹ = (x.det)⁻¹ • x.adjugate := by
    intro x; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [h]
  have h1 : ContDiffOn ℝ ∞ (fun x : Matrix m m ℂ => (x.det)⁻¹) {x | x.det ≠ 0} :=
    (cd_det_aux (m := m)).contDiffOn.inv fun x hx => hx
  exact ContDiffOn.smul (𝕜 := ℝ) (𝕜' := ℂ) h1 (cd_adj_aux (m := m)).contDiffOn

end AuxCD

theorem rhoW_cd_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) : ContDiffOn ℝ ∞ (rhoW lam) (GLs n) := by
  obtain ⟨h1, hmul, hcd⟩ := hR n lam
  have hRinv : ∀ x : Mat n, IsUnit x.det → Rm lam x * Rm lam x⁻¹ = 1 := by
    intro x hx
    have hx' : IsUnit (x⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hx.ringInverse
    rw [← hmul x x⁻¹ hx hx', Matrix.mul_nonsing_inv x hx, h1]
  have hdet : ∀ x ∈ GLs n, (Rm lam x).det ≠ 0 := by
    intro x hx h0
    have hx' : IsUnit x.det := isUnit_iff_ne_zero.2 hx
    have := congrArg Matrix.det (hRinv x hx')
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hA : ContDiffOn ℝ ∞ (fun x : Mat n => (Rm lam x)⁻¹) (GLs n) :=
    cd_inv_aux.comp hcd fun x hx => hdet x hx
  have hct : ContDiff ℝ ∞ (fun x : Mat n => xᴴ) := by
    let f : Mat n →ₗ[ℝ] Mat n :=
      { toFun := fun x => xᴴ
        map_add' := fun x y => Matrix.conjTranspose_add x y
        map_smul' := fun c x => by ext i j; simp [Matrix.conjTranspose_apply] }
    exact (LinearMap.toContinuousLinearMap f).contDiff
  have hB : ContDiffOn ℝ ∞ (fun x : Mat n => Rm lam xᴴ) (GLs n) := by
    refine hcd.comp hct.contDiffOn fun x hx => ?_
    show (xᴴ).det ≠ 0
    rw [Matrix.det_conjTranspose]
    exact fun h => hx (star_eq_zero.1 h)
  refine contDiffOn_pi.2 fun p => contDiffOn_pi.2 fun q => ?_
  have e : (fun x : Mat n => rhoW lam x p q) =
      fun x => (Rm lam x)⁻¹ q.1 p.1 * Rm lam xᴴ q.2 p.2 := by
    funext x; simp [rhoW, Matrix.kroneckerMap_apply, Matrix.transpose_apply]
  rw [e]
  exact ((cd_entry_aux q.1 p.1).comp_contDiffOn hA).mul ((cd_entry_aux q.2 p.2).comp_contDiffOn hB)

theorem swapL_aux {n : ℕ} (lam : Fin n → ℤ) (M : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ) (i j) :
    (swapJ lam * M) i j = M (i.2, i.1) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (i.2, i.1)]
  · simp [swapJ]
  · intro b _ hb
    have : ¬ (i.1 = b.2 ∧ i.2 = b.1) := fun h => hb (Prod.ext h.2.symm h.1.symm)
    simp [swapJ, this]
  · simp

theorem swapR_aux {n : ℕ} (lam : Fin n → ℤ) (M : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ) (i j) :
    (M * swapJ lam) i j = M i (j.2, j.1) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.2, j.1)]
  · simp [swapJ]
  · intro b _ hb
    have : ¬ (b.1 = j.2 ∧ b.2 = j.1) := fun h => hb (Prod.ext h.1 h.2)
    simp [swapJ, this]
  · simp

theorem swap_kron_aux {n : ℕ} (lam : Fin n → ℤ) (A B : Matrix (Jd n lam) (Jd n lam) ℂ) :
    swapJ lam * (A ⊗ₖ B) = (B ⊗ₖ A) * swapJ lam := by
  ext i j
  rw [swapL_aux, swapR_aux]
  simp [Matrix.kroneckerMap_apply, mul_comm]

theorem swap_sq_aux {n : ℕ} (lam : Fin n → ℤ) : swapJ lam * swapJ lam = 1 := by
  ext i j
  rw [swapL_aux]
  simp only [swapJ, Matrix.one_apply, Prod.ext_iff]
  by_cases h : i.1 = j.1 ∧ i.2 = j.2 <;> simp [h] <;> tauto

theorem rm_inv_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) (y : Mat n) (hy : IsUnit y.det) :
    Rm lam y⁻¹ = (Rm lam y)⁻¹ := by
  obtain ⟨h1, hmul, -⟩ := hR n lam
  have hy' : IsUnit (y⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hy.ringInverse
  have : Rm lam y * Rm lam y⁻¹ = 1 := by
    rw [← hmul y y⁻¹ hy hy', Matrix.mul_nonsing_inv y hy, h1]
  exact (Matrix.inv_eq_right_inv this).symm

theorem rm_unit_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) (y : Mat n) (hy : IsUnit y.det) :
    IsUnit (Rm lam y).det := by
  obtain ⟨h1, hmul, -⟩ := hR n lam
  have hy' : IsUnit (y⁻¹).det := by rw [Matrix.det_nonsing_inv]; exact hy.ringInverse
  have : Rm lam y * Rm lam y⁻¹ = 1 := by
    rw [← hmul y y⁻¹ hy hy', Matrix.mul_nonsing_inv y hy, h1]
  exact Matrix.isUnit_det_of_right_inverse this

theorem conj_id_aux (hR : RmLaws) {n : ℕ} (lam : Fin n → ℤ) (x : Mat n) (hx : IsUnit x.det) :
    swapJ lam * rhoW lam (xᴴ)⁻¹ = rhoW lam x * swapJ lam := by
  have hxh : IsUnit (xᴴ).det := by rw [Matrix.det_conjTranspose]; exact hx.star
  have e1 : (Rm lam (xᴴ)⁻¹)⁻¹ = Rm lam xᴴ := by
    rw [rm_inv_aux hR lam _ hxh, Matrix.nonsing_inv_nonsing_inv _ (rm_unit_aux hR lam _ hxh)]
  have e2 : ((xᴴ)⁻¹)ᴴ = x⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_conjTranspose]
  have e : rhoW lam (xᴴ)⁻¹ = (Rm lam xᴴ)ᵀ ⊗ₖ ((Rm lam x)⁻¹)ᵀ := by
    unfold rhoW; rw [e1, e2, rm_inv_aux hR lam _ hx]
  rw [e, swap_kron_aux]
  rfl

theorem inv_deriv_aux {n : ℕ} :
    ∃ L : Mat n →L[ℝ] Mat n, HasFDerivAt (fun x : Mat n => x⁻¹) L 1 ∧ ∀ Y, L Y = -Y := by
  have hdet1 : {x : Mat n | x.det ≠ 0} ∈ nhds (1 : Mat n) :=
    (isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const).mem_nhds (by simp)
  have hinv : DifferentiableAt ℝ (fun x : Mat n => x⁻¹) 1 :=
    ((cd_inv_aux (m := Fin n)).contDiffAt hdet1).differentiableAt (by simp)
  set L := fderiv ℝ (fun x : Mat n => x⁻¹) 1
  refine ⟨L, hinv.hasFDerivAt, fun Y => ?_⟩
  let m2 : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] Mat n :=
    LinearMap.mk₂ ℝ (fun a b => a * b) (fun a a' b => Matrix.add_mul a a' b)
      (fun c a b => Matrix.smul_mul c a b) (fun a b b' => Matrix.mul_add a b b')
      (fun c a b => Matrix.mul_smul a c b)
  let B : Mat n →L[ℝ] Mat n →L[ℝ] Mat n :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap :
      (Mat n →ₗ[ℝ] Mat n) ≃ₗ[ℝ] (Mat n →L[ℝ] Mat n)).toLinearMap ∘ₗ m2)
  have hB : ∀ a b, B a b = a * b := fun a b => rfl
  have hD := B.hasFDerivAt_of_bilinear (hasFDerivAt_id (𝕜 := ℝ) (1 : Mat n)) hinv.hasFDerivAt
  have hconst : (fun y : Mat n => B (id y) (y⁻¹)) =ᶠ[nhds 1] fun _ => (1 : Mat n) := by
    filter_upwards [hdet1] with y hy
    rw [hB]; exact Matrix.mul_nonsing_inv y (isUnit_iff_ne_zero.2 hy)
  have h0 := hD.unique ((hasFDerivAt_const (1 : Mat n) (1 : Mat n)).congr_of_eventuallyEq hconst)
  have := congrArg (fun T : Mat n →L[ℝ] Mat n => T Y) h0
  have e : B 1 (L Y) + B Y (1 : Mat n)⁻¹ = 0 := this
  rw [hB, hB, inv_one, Matrix.one_mul, Matrix.mul_one] at e
  exact eq_neg_of_add_eq_zero_left e
theorem solution (hR : RmLaws) : SwapLaws := by
  intro n lam
  refine ⟨swap_sq_aux lam, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    have : star (swapJ lam) = swapJ lam := by
      ext i j
      simp only [Matrix.star_apply, swapJ]
      by_cases h : j.1 = i.2 ∧ j.2 = i.1
      · rw [if_pos h, if_pos ⟨h.2.symm, h.1.symm⟩, star_one]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2.symm, h'.1.symm⟩), star_zero]
    rw [this, swap_sq_aux]
  · exact fun x hx => conj_id_aux hR lam x hx
  · intro X hX
    obtain ⟨L, hL, hLY⟩ := inv_deriv_aux (n := n)
    have hGL : GLs n ∈ nhds (1 : Mat n) :=
      (isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const).mem_nhds (by simp)
    have hρ : DifferentiableAt ℝ (rhoW lam) 1 :=
      ((rhoW_cd_aux hR lam).contDiffAt hGL).differentiableAt (by simp)
    set D := fderiv ℝ (rhoW lam) 1 with hDdef
    let ct : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
      { toFun := fun x => xᴴ
        map_add' := fun x y => Matrix.conjTranspose_add x y
        map_smul' := fun c x => by ext i j; simp [Matrix.conjTranspose_apply] }
    have hct : ∀ x, ct x = xᴴ := fun x => rfl
    have hφ : HasFDerivAt (fun x : Mat n => (xᴴ)⁻¹) (L.comp ct) 1 := by
      have h1 : HasFDerivAt (fun x : Mat n => x⁻¹) L (ct 1) := by
        rw [hct, Matrix.conjTranspose_one]; exact hL
      exact h1.comp 1 ct.hasFDerivAt
    let lm : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ →L[ℝ]
        Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M => swapJ lam * M
        map_add' := fun M N => Matrix.mul_add _ M N
        map_smul' := fun c M => Matrix.mul_smul _ c M }
    let rm : Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ →L[ℝ]
        Matrix (Jd n lam × Jd n lam) (Jd n lam × Jd n lam) ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun M => M * swapJ lam
        map_add' := fun M N => Matrix.add_mul M N _
        map_smul' := fun c M => Matrix.smul_mul c M _ }
    have hF : HasFDerivAt (fun x : Mat n => swapJ lam * rhoW lam (xᴴ)⁻¹) (lm.comp (D.comp (L.comp ct))) 1 := by
      have h1 : HasFDerivAt (rhoW lam) D (((1 : Mat n)ᴴ)⁻¹) := by
        rw [Matrix.conjTranspose_one, inv_one]; exact hρ.hasFDerivAt
      have h2 : HasFDerivAt (rhoW lam ∘ fun x : Mat n => (xᴴ)⁻¹) (D.comp (L.comp ct)) 1 := h1.comp 1 hφ
      exact lm.hasFDerivAt.comp 1 h2
    have hG : HasFDerivAt (fun x : Mat n => rhoW lam x * swapJ lam) (rm.comp D) 1 :=
      rm.hasFDerivAt.comp 1 hρ.hasFDerivAt
    have heq : (fun x : Mat n => swapJ lam * rhoW lam (xᴴ)⁻¹) =ᶠ[nhds 1] fun x => rhoW lam x * swapJ lam := by
      filter_upwards [hGL] with x hx
      exact conj_id_aux hR lam x (isUnit_iff_ne_zero.2 hx)
    have hu := hF.unique (hG.congr_of_eventuallyEq heq)
    have e : swapJ lam * D (L Xᴴ) = D X * swapJ lam := congrArg (fun T => T X) hu
    rw [hX.eq, hLY, map_neg, Matrix.mul_neg] at e
    rw [← e, neg_neg]
  · intro A B
    simp only [Matrix.trace, Matrix.diag]
    simp only [swapR_aux]
    simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Fintype.sum_prod_type]

