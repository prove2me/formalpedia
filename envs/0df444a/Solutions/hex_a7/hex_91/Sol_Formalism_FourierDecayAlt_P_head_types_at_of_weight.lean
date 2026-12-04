-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.head_types_at_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:16:34.861262+00:00
-- url     : https://prove2.me/submissions/3c5d64eb-83c3-476a-a090-de434437eac4

import Definitions.hex_2c.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DetCornerMatrixLevelZero
import Definitions.hex_63.hex_ed.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CastVMulVecLift
import Definitions.hex_e7.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentLevelZeroEqOne
import Definitions.hex_fc.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadTypesAtOfWeight
import Theorems.hex_35.hex_81.Thm_Formalism_FourierDecayAlt_P_PBI_exAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Topx1
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBI.HeadWeightAt → PBI.HeadTypesAt := by
  intro hW Wp Wq _ _ _ _ _ _ P p F w X μ L st Cb ν'r m₀r hD hI hC hCut hLev x hx γ₀ hγG hζ hγF
  exact ⟨fun Ψ => PBI.exAt p hLev Ψ x hx hγG hζ hγF,
    hW Wp Wq P p F w X μ L st Cb ν'r m₀r hD hI hC hCut hLev x hx γ₀ hγG hζ hγF⟩
end Formalism.FourierDecayAlt.P
