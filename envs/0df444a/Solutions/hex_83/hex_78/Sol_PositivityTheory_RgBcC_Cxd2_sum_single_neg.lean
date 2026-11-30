-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.sum_single_neg
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:27:51.546893+00:00
-- url     : https://prove2.me/submissions/f188cb33-9d88-4f5c-ab94-4e9b80f6ee34

import Definitions.hex_e8.hex_99.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtInvLine
import Definitions.hex_3a.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_HasDerivAtRmOne
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix
open scoped ContDiff
section
open scoped Matrix.Norms.Operator
theorem aux_curve {n : ℕ} (c X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => c + t • X) X 0 := by
  have h : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    have := (hasDerivAt_id (0:ℝ)).smul_const X
    rw [one_smul] at this
    exact this
  exact h.const_add c

theorem aux_invd {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t : ℝ => (1 + t • X)⁻¹) (-X) 0 := by
  have h1 := aux_curve (1 : Matrix (Fin n) (Fin n) ℂ) X
  have h2 := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix (Fin n) (Fin n) ℂ)ˣ)
  have e0 : ((1 : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 + (0:ℝ) • X := by
    rw [zero_smul, add_zero, Units.val_one]
  rw [e0] at h2
  have h3 := h2.comp_hasDerivAt (0:ℝ) h1
  have e : (fun t : ℝ => (1 + t • X)⁻¹) = (Ring.inverse ∘ fun t : ℝ => (1 : Matrix (Fin n) (Fin n) ℂ) + t • X) := by
    funext t
    exact Matrix.nonsing_inv_eq_ringInverse _
  rw [e]
  refine h3.congr_deriv ?_
  simp
end
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxd2
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end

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
theorem _root_.solution {lam : Fin n → ℤ} (a b : Fin n) (z : ℂ) (A : Fin n → Fin n → Matrix (Jd n lam) (Jd n lam) ℂ) :
    ∑ c, ∑ d, (-(Matrix.single a b z : Mat n)ᴴ) c d • A c d = (-star z) • A b a  := by
  rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
  · rw [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.single_apply_same]
  · intro d _ hd
    rw [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hd h.1.symm),
      star_zero, neg_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro c _ hc
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [Matrix.neg_apply, Matrix.conjTranspose_apply, Matrix.single_apply_of_ne _ _ _ _ _ (fun h => hc h.2.symm),
      star_zero, neg_zero, zero_smul]
  · intro h; exact absurd (Finset.mem_univ _) h

