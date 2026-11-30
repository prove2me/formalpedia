-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.conj_lie
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:27:57.126021+00:00
-- url     : https://prove2.me/submissions/e9c2d3c5-81c8-466c-b8c1-8f6e062fd76c

import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Formalism.BasicNotions.Host.cmStar Matrix.normedAddCommGroup Matrix.normedSpace
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ}
    (hX : X ∈ lieAt V τ) :
    (M.fr τ * X * (M.fr τ)⁻¹)ᴴ * PI.UpqRep.Jm (M.ε τ) +
      PI.UpqRep.Jm (M.ε τ) * (M.fr τ * X * (M.fr τ)⁻¹) = 0  := by
  have hd : IsUnit (M.fr τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (M.fr_unit τ)
  set P := M.fr τ with hP
  set J := PI.UpqRep.Jm (M.ε τ) with hJ
  have hg : Pᴴ * J * P = gramAt D V τ := M.fr_gram τ
  have hX' : Xᴴ * gramAt D V τ + gramAt D V τ * X = 0 := hX
  set Y := P * X * P⁻¹ with hY
  have e1 : Y * P = P * X := by
    rw [hY, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.mul_one]
  have key : Pᴴ * (Yᴴ * J + J * Y) * P = 0 := by
    have a : Pᴴ * (Yᴴ * J) * P = (Y * P)ᴴ * J * P := by
      rw [Matrix.conjTranspose_mul Y P]; simp only [Matrix.mul_assoc]
    have b : Pᴴ * (J * Y) * P = Pᴴ * J * (Y * P) := by simp only [Matrix.mul_assoc]
    rw [Matrix.mul_add, Matrix.add_mul, a, b, e1, Matrix.conjTranspose_mul, ← hX', ← hg]
    simp only [Matrix.mul_assoc]
  have hu : IsUnit P := M.fr_unit τ
  have hu' : IsUnit Pᴴ := hu.star
  have h1 := (hu.mul_left_eq_zero).mp key
  exact (hu'.mul_right_eq_zero).mp h1

