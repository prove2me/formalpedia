-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.hsInner_types
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:39:44.688745+00:00
-- url     : https://prove2.me/submissions/581ded28-795c-4968-8017-97d46e9583d8

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Mathlib.Tactic
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
noncomputable section
theorem _root_.solution {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
    {π : B.Mat P.k P.r → (Wp →L[ℂ] Wp)} {z e : Fin (2 * P.r + P.k + 1) → ℂ} (TP : Top.TypeProj P π z e)
    (X Y : Wq →L[ℂ] Wp) (hX : ∑ ρ : M.Ty P, (TP.E ρ).comp X = X) :
    ∑ ρ : M.Ty P, B.hsInner ((TP.E ρ).comp X) ((TP.E ρ).comp Y) = B.hsInner X Y  := by
  have hX' : ∀ v : Wq, ∑ ρ : M.Ty P, TP.E ρ (X v) = X v := by
    intro v
    have := congrArg (fun T : Wq →L[ℂ] Wp => T v) hX
    simpa [ContinuousLinearMap.sum_apply] using this
  have key : ∀ (ρ : M.Ty P) (a b : Wp), inner ℂ (TP.E ρ a) (TP.E ρ b) = inner ℂ a (TP.E ρ b) := by
    intro ρ a b
    rw [TP.selfAdj]
    have := TP.idem ρ
    have h2 : TP.E ρ (TP.E ρ b) = TP.E ρ b := by
      have := congrArg (fun T : Wp →L[ℂ] Wp => T b) (TP.idem ρ)
      simpa using this
    rw [h2]
  unfold B.hsInner B.hsVec
  simp only [PiLp.inner_apply, ContinuousLinearMap.comp_apply, WithLp.ofLp_toLp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [key]
  rw [← inner_sum, hX']

