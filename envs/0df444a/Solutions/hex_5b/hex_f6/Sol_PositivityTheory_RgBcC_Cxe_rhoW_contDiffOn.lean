-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxe.rhoW_contDiffOn
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T10:08:23.747506+00:00
-- url     : https://prove2.me/submissions/6b3961d1-c48c-4f99-b8b6-4f20d179a0da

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
theorem solution (hR : RmLaws) (lam : Fin n → ℤ) : ContDiffOn ℝ ∞ (rhoW lam) (GLs n) := by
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

