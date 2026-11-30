-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxe.contDiff_Mt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T15:25:35.001675+00:00
-- url     : https://prove2.me/submissions/906058b3-2e51-4984-8227-662ebe4b8979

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
theorem cd_quad_aux {m : Type} [Fintype m] [DecidableEq m] (A : Matrix m m ℂ) :
    ContDiff ℝ ∞ (fun y : Matrix m m ℂ => y * A * yᴴ) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine ContDiff.sum fun l _ => ContDiff.mul (ContDiff.sum fun k _ => ?_) ?_
  · exact (cd_entry_aux i k).mul contDiff_const
  · have : ContDiff ℝ ∞ (fun y : Matrix m m ℂ => Complex.conjCLE (y j l)) :=
      Complex.conjCLE.contDiff.comp (cd_entry_aux j l)
    exact this
theorem solution : ContDiff ℝ ∞ (fun y : Mat n => Mt y) := by
  let cfL : Mat n →L[ℝ] (Md n → ℂ) := LinearMap.toContinuousLinearMap (cf n)
  refine contDiff_pi.2 fun p => contDiff_pi.2 fun q => ?_
  exact (contDiff_apply ℝ ℂ p).comp (cfL.contDiff.comp (cd_quad_aux (hbM q)))

