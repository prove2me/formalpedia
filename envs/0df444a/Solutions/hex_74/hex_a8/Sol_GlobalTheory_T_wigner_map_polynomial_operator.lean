-- Prove2me | solution 1 for GlobalTheory.T.wigner_map_polynomial_operator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:31:30.151429+00:00
-- url     : https://prove2.me/submissions/629fb047-f938-4fd4-a6bf-cad4224cf4b3

import Mathlib
import Definitions.hex_dc.hex_fc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapPolynomialOperator
import Definitions.hex_43.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShiftAtRExistsEq
import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_95.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_Jets_WigMap
import Definitions.hex_93.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_WeylGroupActions_WignerMapPolynomialOperatorStatement
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_3b.hex_1a.Thm_GlobalTheory_CompanionTheory_WigOmgPoly_polyOp_wigMap_omg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.CutBP2 Formalism.FourierDecayAlt.P.CutBPEq Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Wq : Type) [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (Wq' : Type) [NormedAddCommGroup Wq'] [InnerProductSpace ℂ Wq'] (k r : ℕ) (z z' : (Fin (2 * r + k + 1) → ℂ)) (π' : B.Mat k r → (Wq →L[ℂ] Wq)) (π'' : B.Mat k r → (Wq' →L[ℂ] Wq')) (d : ℕ) (A : (Fin (2 * r + k + 1) → ℂ) → (Wq' →L[ℂ] Wq)), inWb k r z → 0 < Tz k r z → inWb k r z' → 0 < Tz k r z' → GlobalTheory.WigSh.WigMap k r z' π'' π' d A → PolyOp (d * (r + 1)) (fun g : B.Mat k r => A (GlobalTheory.WigSh.omg k r z z' (g))) := by
  first | exact @GlobalTheory.CompanionTheory.WigOmgPoly.polyOp_wigMap_omg | exact GlobalTheory.CompanionTheory.WigOmgPoly.polyOp_wigMap_omg | (intros; apply GlobalTheory.CompanionTheory.WigOmgPoly.polyOp_wigMap_omg <;> assumption)
end _root_.GlobalTheory.T
