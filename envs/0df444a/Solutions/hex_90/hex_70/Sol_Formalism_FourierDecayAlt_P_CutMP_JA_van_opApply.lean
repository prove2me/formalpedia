-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.van_opApply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:50:00.399996+00:00
-- url     : https://prove2.me/submissions/6e7f78be-3821-4fc3-8a5f-9cec4287e3f1

import Definitions.hex_a0.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAQQ
import Definitions.hex_58.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDAsm
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_e4.hex_b6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SeminormCompletion
import Definitions.hex_6a.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAAsm
import Theorems.hex_a0.hex_ac.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_opApply_van
import Theorems.hex_d5.hex_64.Thm_Formalism_FourierDecayAlt_P_Ux8_cont_Gf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt MeasureTheory
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open NumberField Formalism.FourierDecayAlt.P.CutMP Classical
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)]
  [∀ x, NormedAddCommGroup (Wq x)] [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wq x)]
variable {S : C.HidaSetting E Wp Wq} {T : ∀ v : Fin S.f, D.LevTower S.G.k S.G.r (Wp (S.pl v)) (Wq (S.pl v))} {v : Fin S.f}
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution (Θ : OpT S v) {ε : ℝ} {J : GFn S v} (h : Van S T v ε J) : Van S T v ε (B.opApply Θ J) := by
  have hU : IsOpen {g : B.Mat S.G.k S.G.r | GfP S T v g < ε} :=
    isOpen_lt (Formalism.FourierDecayAlt.P.Ux8.cont_Gf _ _ _ _) continuous_const
  intro g hg
  exact opApply_van Θ hU (fun g hg => h g hg) g hg
end Formalism.FourierDecayAlt.P.CutMP.JA
