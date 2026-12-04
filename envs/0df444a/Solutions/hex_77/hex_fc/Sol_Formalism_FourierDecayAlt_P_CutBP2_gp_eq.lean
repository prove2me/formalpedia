-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP2.gp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:52:07.714361+00:00
-- url     : https://prove2.me/submissions/ddee04f5-c432-4854-b275-d0f388b5b5a3

import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_00.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSqLeShifted
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP2
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB Formalism.QuantumDeterminants MeasureTheory
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq Wqp Wqm : Type}
  [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
  [NormedAddCommGroup Wqp] [InnerProductSpace ℂ Wqp] [FiniteDimensional ℂ Wqp]
  [NormedAddCommGroup Wqm] [InnerProductSpace ℂ Wqm] [FiniteDimensional ℂ Wqm]
  {up up' um um' : ℕ → ℝ}
namespace Formalism.FourierDecayAlt.P.CutBP2
theorem _root_.solution {Wq' : Type} [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] [FiniteDimensional ℂ Wq']
    (p : KB.Pl P Wp Wq) (q : KB.Pl (shP P up up') Wp Wq') (h : TTp q = TTp p) (γ : C.LPt) : Gp q γ = Gp p γ := by
  unfold Gp; rw [h]; rfl
end Formalism.FourierDecayAlt.P.CutBP2
