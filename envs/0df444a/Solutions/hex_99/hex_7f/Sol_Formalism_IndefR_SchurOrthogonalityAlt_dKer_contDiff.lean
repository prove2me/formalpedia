-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.dKer_contDiff
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:27:53.305323+00:00
-- url     : https://prove2.me/submissions/fbfd5fd8-03fe-40cf-93ee-518f13c57efb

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW

theorem aux_dk {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) (Φ : Matrix (Fin n) (Fin n) ℂ → ℂ) (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (fun m => fderiv ℝ Φ m (-Z * m)) := by
  have h2 : ContDiff ℝ ∞ fun m : Matrix (Fin n) (Fin n) ℂ => -Z * m :=
    (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ (-Z))).contDiff
  exact (hΦ.contDiff_fderiv_apply (m := ∞) (by simp)).comp (contDiff_id.prodMk h2)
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
theorem _root_.solution {Z : Matrix (Fin n) (Fin n) ℂ} {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) : ContDiff ℝ ∞ (dKer Z Φ)  := by
  exact aux_dk Z Φ hΦ

