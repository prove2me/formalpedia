-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.conj_back_mem
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:27:57.599279+00:00
-- url     : https://prove2.me/submissions/385aeb25-c66d-4d79-b954-174a8c0416b4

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
theorem _root_.solution (M : DSModel V S) (τ : D.what₂.Tau) (h : PI.UpqRep.UJ (M.ε τ)) :
    (M.fr τ)⁻¹ * PI.UpqRep.umat h * M.fr τ ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ)  := by
  have hk : (PI.UpqRep.umat h)ᴴ * Formalism.REAL.Jm (M.ε τ) * PI.UpqRep.umat h = Formalism.REAL.Jm (M.ε τ) := h.2
  have hd : IsUnit (M.fr τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (M.fr_unit τ)
  set P := M.fr τ with hP
  set J := Formalism.REAL.Jm (M.ε τ) with hJ
  set k := PI.UpqRep.umat h with hkk
  have e1 : P * (P⁻¹ * k * P) = k * P := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, Matrix.one_mul]
  show (P⁻¹ * k * P)ᴴ * gramAt D V τ * (P⁻¹ * k * P) = gramAt D V τ
  set X := P⁻¹ * k * P with hX
  have hg : Pᴴ * J * P = gramAt D V τ := M.fr_gram τ
  calc Xᴴ * gramAt D V τ * X = (P * X)ᴴ * J * (P * X) := by
        rw [← hg, Matrix.conjTranspose_mul P X]; simp only [Matrix.mul_assoc]
    _ = Pᴴ * (kᴴ * J * k) * P := by
        rw [e1, Matrix.conjTranspose_mul k P]; simp only [Matrix.mul_assoc]
    _ = gramAt D V τ := by rw [hk, hg]

