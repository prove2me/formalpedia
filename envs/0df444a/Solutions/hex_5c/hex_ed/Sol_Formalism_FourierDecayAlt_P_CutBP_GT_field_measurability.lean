-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.GT.field_measurability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:19:46.791048+00:00
-- url     : https://prove2.me/submissions/48fb10c2-7beb-40f9-a5bf-75587562666b

import Definitions.hex_b0.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopVec
import Definitions.hex_d0.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormsJointContinuity
import Definitions.hex_ec.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LastBlockDecay
import Definitions.hex_6e.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopFields
import Theorems.hex_f4.hex_37.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_gT_cont
import Theorems.hex_9b.hex_c3.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_btT_eq_piecewise

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.GT
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
set_option maxHeartbeats 1000000
namespace Formalism.FourierDecayAlt.P.CutBP.GT
theorem _root_.solution : FieldMeas := by
  intro P Wp Wq _ _ _ _ _ _ I _ p nn F w c Fi L hV b s hb hs hbs h hh
  rw [btT_eq_piecewise]
  letI : MeasurableSpace (HT I Wp Wq) := borel _
  haveI : BorelSpace (HT I Wp Wq) := ⟨rfl⟩
  exact ((gT_cont hV hb hs hbs hh).measurable_piecewise continuousOn_const
    (measurableSet_singleton 0).compl).stronglyMeasurable
end Formalism.FourierDecayAlt.P.CutBP.GT
