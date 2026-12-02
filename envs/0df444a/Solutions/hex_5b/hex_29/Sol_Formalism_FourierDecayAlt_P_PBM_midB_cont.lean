-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.midB_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:11.194915+00:00
-- url     : https://prove2.me/submissions/064c07fd-7471-43b5-8b6f-1fe4f2261478

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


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
variable {k : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (o ρ : ℕ) : Continuous (midB (k := k) o ρ) := by
  unfold midB
  exact continuous_pi fun a => continuous_pi fun b =>
    (continuous_apply (levPos k o ρ b)).comp (continuous_apply (levPos k o ρ a))
end Formalism.FourierDecayAlt.P.PBM
