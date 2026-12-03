-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBM.GV_inv_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:49:30.027192+00:00
-- url     : https://prove2.me/submissions/7f946ec0-016c-4a2e-a20c-2e3d2b7d9d87

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (y : B.Mat k ρ) (hy : y ∈ B.GV k ρ) : y⁻¹ ∈ B.GV k ρ :=
  (Formalism.FourierDecayAlt.P.unitary_group_closed k ρ).inv_mem y hy
end Formalism.FourierDecayAlt.P.PBM
