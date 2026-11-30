-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerB.dZv_smul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:56:17.230113+00:00
-- url     : https://prove2.me/submissions/0f199335-4669-42aa-bfb8-ad40c61f66d2

import Definitions.hex_79.hex_23.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsRealSmulRight
import Definitions.hex_3e.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormCDZPsiCLe
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Matrix MeasureTheory Filter
open scoped ComplexConjugate ContDiff Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB

end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerB
open Formalism.FourierDecayAlt.P5.HerA
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem _root_.solution {φ : ℂ → ℂ} {A : ℂ → (Wq →L[ℂ] Wp)} {c : ℂ} (hφ : DifferentiableAt ℝ φ c)
    (hA : DifferentiableAt ℝ A c) : dZv (fun w => φ w • A w) c = NF.dZ φ c • A c + φ c • dZv A c  := by
  show (1 / 2 : ℂ) • (fderiv ℝ (fun w => φ w • A w) c 1 - Complex.I • fderiv ℝ (fun w => φ w • A w) c Complex.I) = ((1 / 2 : ℂ) * (fderiv ℝ φ c 1 - Complex.I * fderiv ℝ φ c Complex.I)) • A c + φ c • ((1 / 2 : ℂ) • (fderiv ℝ A c 1 - Complex.I • fderiv ℝ A c Complex.I))
  rw [fderiv_fun_smul hφ hA]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply]
  module

