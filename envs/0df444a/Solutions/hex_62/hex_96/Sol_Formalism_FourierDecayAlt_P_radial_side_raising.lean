-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.radial_side_raising
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:59:36.047327+00:00
-- url     : https://prove2.me/submissions/409f21a2-606d-4925-bb97-7c629fd5e56d

import Definitions.hex_34.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadAATopOfParts
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_55.hex_e7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialSideRaising
import Theorems.hex_02.hex_8f.Thm_Formalism_FourierDecayAlt_P_PBN_radSide_chain
import Theorems.hex_74.hex_0c.Thm_Formalism_FourierDecayAlt_P_TLB_rma_pref_take
import Theorems.hex_59.hex_4f.Thm_Formalism_FourierDecayAlt_P_TLB_tprod_take_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBN
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : PBN.RadSideA := by
  intro k r z z' Wp Wq _ _ _ _ _ π π' X L y hL Ψ x hx
  have e : L.Ar y = (Formalism.FourierDecayAlt.P.JCx2.rma_pref L y r) 0 0 := by
    rw [R.LevelData.Ar, Formalism.FourierDecayAlt.P.TLB.rma_pref_take, ← Formalism.FourierDecayAlt.P.TLB.tprod_take_all]
  rw [e]
  exact (radSide_chain X L hL y r le_rfl Ψ x hx).1
end Formalism.FourierDecayAlt.P
