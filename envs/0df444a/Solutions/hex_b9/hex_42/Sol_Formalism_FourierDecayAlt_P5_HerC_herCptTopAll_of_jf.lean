-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.HerC.herCptTopAll_of_jf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:26:11.254837+00:00
-- url     : https://prove2.me/submissions/bfb0b6b0-bbbd-4f79-9803-2c953c290884

import Definitions.hex_9c.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StepFormCptAllOfStepFormAll
import Definitions.hex_ba.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HerAnalyticFOfCls
import Definitions.hex_1c.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferWordEntriesMem
import Definitions.hex_92.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpLEqZeroOfEventually
import Theorems.hex_97.hex_a1.Thm_Formalism_FourierDecayAlt_P5_HerC_lcSub_le_cptSub
import Theorems.hex_b4.hex_d5.Thm_Formalism_FourierDecayAlt_P5_HerC_herKc_le_lc
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.HerC
theorem _root_.solution (hJ : JFCptLocAll) : HerCptTopAll := by
  intro Wp Wq _ _ _ _ _ _ S _ _ P z z' π π' X μ L st l0 D hD hl1 hl2 hz hz' hπ hπ'
  refine (herKc_le_lc X hD.2.2.1
    (fun F Φ hF hR => hJ Wp Wq P z z' π π' D F Φ hD.1 hz hz' hπ hπ' hF hR) (Fin.last P.r)).trans ?_
  exact lcSub_le_cptSub
end Formalism.FourierDecayAlt.P5.HerC
