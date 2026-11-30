-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.vecw_good_of_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:55:35.108889+00:00
-- url     : https://prove2.me/submissions/a8762212-b1e4-4a2a-a64f-24d2dc44c5f2

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {P : M.Par} {π : B.Mat P.k P.r → (Wp →L[ℂ] Wp)} {z e : Fin (2 * P.r + P.k + 1) → ℂ}
    (TP : Formalism.FourierDecayAlt.Top.TypeProj P π z e) {Bs₀ : Fin (P.k - 1) → Fin (2 * P.r + P.k + 1) → ℂ}
    (hB₀ : Q.IsFrameOf P.k P.r [z, e] Bs₀) (ρ0 : M.Ty P) (x : Wp)
    (hx : ∀ w : ℂ, Q.capRep P.k P.r π Bs₀ w x = M.xC P ρ0 (w - ((P.k : ℂ) - 2) / 2) • x) :
    ∑ ρ, TP.E ρ x = x := by
  have h0 : TP.E ρ0 x = x := TP.full Bs₀ hB₀ ρ0 x hx
  rw [Finset.sum_eq_single ρ0]
  · exact h0
  · intro ρ _ hne
    have h1 : (TP.E ρ).comp (TP.E ρ0) = 0 := TP.orth ρ ρ0 hne
    calc TP.E ρ x = TP.E ρ (TP.E ρ0 x) := by rw [h0]
      _ = ((TP.E ρ).comp (TP.E ρ0)) x := rfl
      _ = 0 := by rw [h1, ContinuousLinearMap.zero_apply]
  · intro hn
    exact absurd (Finset.mem_univ ρ0) hn
end Formalism.FourierDecayAlt.P.Topx1
