-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.rmAnti_of
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T14:05:23.115265+00:00
-- url     : https://prove2.me/submissions/7f71ce79-afa7-4ea4-a39e-82f6dcfe5e82

import Definitions.hex_3a.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtRmOne
import Definitions.hex_e8.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtInvLine
import Theorems.hex_c9.hex_f0.Thm_PositivityTheory_RgBcC_rmLaws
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
open scoped ContDiff
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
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

theorem left_gen_aux {n : ℕ} {J : Type} [Fintype J] [DecidableEq J] (φ : Mat n → Matrix J J ℂ)
    (D' : Mat n →L[ℝ] Matrix J J ℂ) (hD' : HasFDerivAt φ D' 1) (x : Mat n) (hx : x ∈ GLs n)
    (hmul : ∀ y ∈ GLs n, φ y = φ x * φ (x⁻¹ * y)) :
    HasFDerivAt φ
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun M => φ x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
           map_smul' := fun c M => Matrix.mul_smul _ c M } : Matrix J J ℂ →ₗ[ℝ] Matrix J J ℂ)).comp
        (D'.comp (LinearMap.toContinuousLinearMap
          ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
             map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)))) x := by
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  set lx : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
       map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)
  set lm : Matrix J J ℂ →L[ℝ] Matrix J J ℂ := LinearMap.toContinuousLinearMap
    ({ toFun := fun M => φ x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
       map_smul' := fun c M => Matrix.mul_smul _ c M } : Matrix J J ℂ →ₗ[ℝ] Matrix J J ℂ)
  have hd1' : HasFDerivAt φ D' (lx x) := by
    rw [show lx x = 1 from Matrix.nonsing_inv_mul x hxu]; exact hD'
  have hg : HasFDerivAt (fun y => lm (φ (lx y))) (lm.comp (D'.comp lx)) x :=
    lm.hasFDerivAt.comp x (hd1'.comp x lx.hasFDerivAt)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hGo.mem_nhds hx] with y hy
  exact hmul y hy


theorem rm_left_aux {n : ℕ} (lam : Fin n → ℤ) (x : Mat n) (hx : x ∈ GLs n) :
    HasFDerivAt (Rm lam)
      ((LinearMap.toContinuousLinearMap
        ({ toFun := fun M => Rm lam x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
           map_smul' := fun c M => Matrix.mul_smul _ c M } :
          Matrix (Jd n lam) (Jd n lam) ℂ →ₗ[ℝ] Matrix (Jd n lam) (Jd n lam) ℂ)).comp
        ((fderiv ℝ (Rm lam) 1).comp (LinearMap.toContinuousLinearMap
          ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
             map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)))) x := by
  have hR := PositivityTheory.RgBcC.rmLaws n lam
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  have hd1 : DifferentiableAt ℝ (Rm lam) 1 :=
    (hR.2.2.contDiffAt (hGo.mem_nhds (by simp [GLs]))).differentiableAt (by simp)
  set lx : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    ({ toFun := fun y => x⁻¹ * y, map_add' := fun y y' => Matrix.mul_add _ y y',
       map_smul' := fun c y => Matrix.mul_smul _ c y } : Mat n →ₗ[ℝ] Mat n)
  set lm : Matrix (Jd n lam) (Jd n lam) ℂ →L[ℝ] Matrix (Jd n lam) (Jd n lam) ℂ :=
    LinearMap.toContinuousLinearMap
    ({ toFun := fun M => Rm lam x * M, map_add' := fun M M' => Matrix.mul_add _ M M',
       map_smul' := fun c M => Matrix.mul_smul _ c M } :
      Matrix (Jd n lam) (Jd n lam) ℂ →ₗ[ℝ] Matrix (Jd n lam) (Jd n lam) ℂ)
  have hd1' : HasFDerivAt (Rm lam) (fderiv ℝ (Rm lam) 1) (lx x) := by
    rw [show lx x = 1 from Matrix.nonsing_inv_mul x hxu]; exact hd1.hasFDerivAt
  have hg : HasFDerivAt (fun y => lm (Rm lam (lx y))) (lm.comp ((fderiv ℝ (Rm lam) 1).comp lx)) x :=
    lm.hasFDerivAt.comp x (hd1'.comp x lx.hasFDerivAt)
  refine hg.congr_of_eventuallyEq ?_
  filter_upwards [hGo.mem_nhds hx] with y hy
  have hyu : IsUnit y.det := isUnit_iff_ne_zero.2 hy
  have hxy : IsUnit (x⁻¹ * y).det := by
    rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hxu.ringInverse.mul hyu
  show Rm lam y = Rm lam x * Rm lam (x⁻¹ * y)
  rw [← hR.2.1 x _ hxu hxy, Matrix.mul_nonsing_inv_cancel_left _ _ hxu]

theorem rd_hol_aux (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (N : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) {x : Mat n} (hx : x ∈ GLs n) (X : Mat n) :
    Rd X (fun y => (Rm lam y * N) i j) x = (Rm lam x * (∑ a, ∑ b, X a b • At lam a b) * N) i j := by
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  let E : Matrix (Jd n lam) (Jd n lam) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M * N) i j
      map_add' := fun M M' => by simp [Matrix.add_mul]
      map_smul' := fun r M => by simp [Matrix.smul_mul] }
  have hf := E.hasFDerivAt.comp x (rm_left_aux lam x hx)
  unfold Rd
  refine (congrArg (fun T => T (x * X)) hf.fderiv).trans ?_
  show ((Rm lam x * (fderiv ℝ (Rm lam) 1) (x⁻¹ * (x * X))) * N) i j = _
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hxu]
  have e : (fderiv ℝ (Rm lam) 1) X = ∑ a, ∑ b, X a b • At lam a b := hD n lam hlam X
  rw [e]

theorem rd_anti_aux (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (N : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) {x : Mat n} (hx : x ∈ GLs n) (X : Mat n) :
    Rd X (fun y => (Rm lam (y⁻¹)ᴴ * N) i j) x = (Rm lam (x⁻¹)ᴴ * (∑ a, ∑ b, (-Xᴴ) a b • At lam a b) * N) i j := by
  have hR := PositivityTheory.RgBcC.rmLaws n lam
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  have hxu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  have hd1 : DifferentiableAt ℝ (Rm lam) 1 :=
    (hR.2.2.contDiffAt (hGo.mem_nhds (by simp [GLs]))).differentiableAt (by simp)
  obtain ⟨L, hL, hLY⟩ := inv_deriv_aux (n := n)
  let ct : Mat n →L[ℝ] Mat n := LinearMap.toContinuousLinearMap
    { toFun := fun x => xᴴ
      map_add' := fun x y => Matrix.conjTranspose_add x y
      map_smul' := fun c x => by ext i j; simp [Matrix.conjTranspose_apply] }
  have hct : ∀ y, ct y = yᴴ := fun y => rfl
  have hψ1 : HasFDerivAt (fun y : Mat n => Rm lam (y⁻¹)ᴴ) ((fderiv ℝ (Rm lam) 1).comp (ct.comp L)) 1 := by
    have h1 : HasFDerivAt (fun y : Mat n => (y⁻¹)ᴴ) (ct.comp L) 1 := ct.hasFDerivAt.comp 1 hL
    have h2 : HasFDerivAt (Rm lam) (fderiv ℝ (Rm lam) 1) (((1 : Mat n)⁻¹)ᴴ) := by
      rw [inv_one, Matrix.conjTranspose_one]; exact hd1.hasFDerivAt
    exact h2.comp 1 h1
  have hmul : ∀ y ∈ GLs n, Rm lam (y⁻¹)ᴴ = Rm lam (x⁻¹)ᴴ * Rm lam ((x⁻¹ * y)⁻¹)ᴴ := by
    intro y hy
    have hyu : IsUnit y.det := isUnit_iff_ne_zero.2 hy
    have hxy : IsUnit (x⁻¹ * y).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv]; exact hxu.ringInverse.mul hyu
    have hu1 : IsUnit ((x⁻¹)ᴴ).det := by
      rw [Matrix.det_conjTranspose, Matrix.det_nonsing_inv]; exact hxu.ringInverse.star
    have hu2 : IsUnit (((x⁻¹ * y)⁻¹)ᴴ).det := by
      rw [Matrix.det_conjTranspose, Matrix.det_nonsing_inv]; exact hxy.ringInverse.star
    rw [← hR.2.1 _ _ hu1 hu2, ← Matrix.conjTranspose_mul, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hxu, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hxu, Matrix.mul_one]
  have hψ := left_gen_aux (fun y : Mat n => Rm lam (y⁻¹)ᴴ) _ hψ1 x hx hmul
  let E : Matrix (Jd n lam) (Jd n lam) ℂ →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun M => (M * N) i j
      map_add' := fun M M' => by simp [Matrix.add_mul]
      map_smul' := fun r M => by simp [Matrix.smul_mul] }
  have hf := E.hasFDerivAt.comp x hψ
  unfold Rd
  refine (congrArg (fun T => T (x * X)) hf.fderiv).trans ?_
  show ((Rm lam (x⁻¹)ᴴ * (fderiv ℝ (Rm lam) 1) (ct (L (x⁻¹ * (x * X))))) * N) i j = _
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hxu, hLY, hct, Matrix.conjTranspose_neg]
  have e : (fderiv ℝ (Rm lam) 1) (-Xᴴ) = ∑ a, ∑ b, (-Xᴴ) a b • At lam a b := hD n lam hlam (-Xᴴ)
  rw [e]

theorem dsingle_aux {n : ℕ} (lam : Fin n → ℤ) (a b : Fin n) (c : ℂ) :
    (∑ a', ∑ b', (Matrix.single a b c : Mat n) a' b' • At lam a' b') = c • At lam a b := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Matrix.single_apply, Ne.symm hb']
  · simp
  · intro a' _ ha'; refine Finset.sum_eq_zero fun b' _ => ?_; simp [Matrix.single_apply, Ne.symm ha']
  · simp

theorem eu_hol_aux (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (N : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) {x : Mat n} (hx : x ∈ GLs n) (s : Bool) (a b : Fin n) :
    Eu s a b (fun y => (Rm lam y * N) i j) x = if s then (Rm lam x * At lam a b * N) i j else 0 := by
  unfold Eu
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [rd_hol_aux lam hD hlam N i j hx, rd_hol_aux lam hD hlam N i j hx, dsingle_aux, dsingle_aux]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, one_smul]
  cases s
  · simp only [Bool.false_eq_true, if_false]
    ring_nf; rw [Complex.I_sq]; ring
  · simp only [if_true]
    ring_nf; rw [Complex.I_sq]; ring

theorem eu_anti_aux (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (N : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) {x : Mat n} (hx : x ∈ GLs n) (s : Bool) (a b : Fin n) :
    Eu s a b (fun y => (Rm lam (y⁻¹)ᴴ * N) i j) x = if s then 0 else (Rm lam (x⁻¹)ᴴ * -At lam b a * N) i j := by
  unfold Eu
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [rd_anti_aux lam hD hlam N i j hx, rd_anti_aux lam hD hlam N i j hx]
  rw [show -(Matrix.single a b (1 : ℂ) : Mat n)ᴴ = Matrix.single b a (-1 : ℂ) by
        rw [Matrix.conjTranspose_single]; ext p q; simp only [Matrix.neg_apply, Matrix.single_apply]
        split_ifs <;> simp,
      show -(Matrix.single a b Complex.I : Mat n)ᴴ = Matrix.single b a Complex.I by
        rw [Matrix.conjTranspose_single]; ext p q; simp only [Matrix.neg_apply, Matrix.single_apply]
        split_ifs <;> simp, dsingle_aux, dsingle_aux]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.neg_apply]
  cases s
  · simp only [Bool.false_eq_true, if_false]
    ring_nf; rw [Complex.I_sq]; ring
  · simp only [if_true]
    ring_nf; rw [Complex.I_sq]; ring

theorem eu_congr_aux {n : ℕ} (s : Bool) (a b : Fin n) {f g : Mat n → ℂ} {y : Mat n}
    (h : f =ᶠ[nhds y] g) : Eu s a b f y = Eu s a b g y := by
  unfold Eu Rd
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [h.fderiv_eq]

theorem epow_hol_aux (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (M : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) (m : ℕ) : ∀ a b : Fin n, Set.EqOn (Epow true m a b (fun y => (Rm lam y * M) i j))
      (fun y => (Rm lam y * (At lam ^ m) a b * M) i j) (GLs n) := by
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  induction m with
  | zero =>
    intro a b y _
    simp only [Epow, pow_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  | succ m ih =>
    intro a b y hy
    simp only [Epow]
    rw [Finset.sum_apply]
    have : ∀ c, Eu true a c (Epow true m c b (fun y => (Rm lam y * M) i j)) y =
        (Rm lam y * At lam a c * ((At lam ^ m) c b * M)) i j := by
      intro c
      rw [eu_congr_aux true a c (g := fun y => (Rm lam y * ((At lam ^ m) c b * M)) i j)]
      · rw [eu_hol_aux lam hD hlam _ i j hy]; rfl
      · filter_upwards [hGo.mem_nhds hy] with z hz
        rw [ih c b hz]
        simp only [Matrix.mul_assoc]
    simp only [this]
    rw [pow_succ', show (At lam * At lam ^ m) a b = ∑ c, At lam a c * (At lam ^ m) c b from Matrix.mul_apply,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_assoc]

theorem epow_anti_aux (lam : Fin n → ℤ) (hD : AtDer) (hlam : Antitone lam) (M : Matrix (Jd n lam) (Jd n lam) ℂ)
    (i j : Jd n lam) (m : ℕ) : ∀ a b : Fin n, Set.EqOn (Epow false m a b (fun y => (Rm lam (y⁻¹)ᴴ * M) i j))
      (fun y => (Rm lam (y⁻¹)ᴴ * (Bt lam ^ m) a b * M) i j) (GLs n) := by
  have hGo : IsOpen (GLs n) := isOpen_ne_fun (cd_det_aux (m := Fin n)).continuous continuous_const
  induction m with
  | zero =>
    intro a b y _
    simp only [Epow, pow_zero]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  | succ m ih =>
    intro a b y hy
    simp only [Epow]
    rw [Finset.sum_apply]
    have : ∀ c, Eu false a c (Epow false m c b (fun y => (Rm lam (y⁻¹)ᴴ * M) i j)) y =
        (Rm lam (y⁻¹)ᴴ * Bt lam a c * ((Bt lam ^ m) c b * M)) i j := by
      intro c
      rw [eu_congr_aux false a c (g := fun y => (Rm lam (y⁻¹)ᴴ * ((Bt lam ^ m) c b * M)) i j)]
      · rw [eu_anti_aux lam hD hlam _ i j hy]; rfl
      · filter_upwards [hGo.mem_nhds hy] with z hz
        rw [ih c b hz]
        simp only [Matrix.mul_assoc]
    simp only [this]
    rw [pow_succ', show (Bt lam * Bt lam ^ m) a b = ∑ c, Bt lam a c * (Bt lam ^ m) c b from Matrix.mul_apply,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Matrix.mul_assoc]
theorem solution (hT : AtTraceT) (hD : AtDer) : RmAnti := by
  intro n lam hlam M i j g hg
  refine ⟨fun m => ?_, fun a b => ?_⟩
  · unfold gel
    rw [Finset.sum_apply, Finset.sum_congr rfl fun a _ => epow_anti_aux lam hD hlam M i j m a a hg]
    rw [← Matrix.sum_apply, ← Finset.sum_mul, ← Finset.mul_sum,
      show (∑ a, (Bt lam ^ m) a a) = (Bt lam ^ m).trace from rfl, show Bt lam = Matrix.of fun a b => -(At lam b a) from rfl,
      hT n lam hlam m]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  · rw [eu_anti_aux lam hD hlam M i j hg true a b]; rfl

