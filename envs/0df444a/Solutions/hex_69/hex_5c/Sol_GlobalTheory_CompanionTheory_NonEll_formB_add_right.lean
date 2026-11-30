-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NonEll.formB_add_right
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:19:14.794398+00:00
-- url     : https://prove2.me/submissions/5dfc95dd-b568-4c14-9749-a3f807fcd8ba

import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll

theorem aux_nval {n : ℕ} (D : GL (Fin n) ℂ) : (nrmC D).val = D.val * ((D⁻¹ : GL (Fin n) ℂ).val)ᴴ := rfl

theorem aux_inv {n : ℕ} (D : GL (Fin n) ℂ) (x y : Fin n → ℂ) :
    formB D ((nrmC D).val *ᵥ x) ((nrmC D).val *ᵥ y) = formB D x y := by
  unfold formB
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have key : (nrmC D).valᴴ * ((D⁻¹ : GL (Fin n) ℂ).val * (nrmC D).val) = (D⁻¹ : GL (Fin n) ℂ).val := by
    rw [aux_nval, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc (D⁻¹ : GL (Fin n) ℂ).val D.val, Units.inv_mul, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.conjTranspose_mul, Units.inv_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  rw [Matrix.mul_assoc, key]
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
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
theorem _root_.solution (D : GL (Fin n) ℂ) (x y y' : Fin n → ℂ) :
    formB D x (y + y') = formB D x y + formB D x y'  := by
  unfold formB
  rw [Matrix.mulVec_add, dotProduct_add]

