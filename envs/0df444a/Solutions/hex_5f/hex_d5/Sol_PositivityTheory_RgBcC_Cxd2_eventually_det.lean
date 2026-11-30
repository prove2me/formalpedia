-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxd2.eventually_det
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:28:13.857331+00:00
-- url     : https://prove2.me/submissions/86398c57-01a9-4eef-b9be-e463c07287a9

import Definitions.hex_a5.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_InverseLineDerivatives_AtTraceT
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
theorem _root_.solution (X : Mat n) : ∀ᶠ t : ℝ in nhds 0, IsUnit (1 + t • X).det  := by
  have c : Continuous fun t : ℝ => (1 + t • X).det :=
    (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have h : (1 + (0:ℝ) • X).det ≠ 0 := by
    rw [zero_smul, add_zero, Matrix.det_one]; exact one_ne_zero
  filter_upwards [c.continuousAt.eventually_ne h] with t ht
  exact isUnit_iff_ne_zero.mpr ht

