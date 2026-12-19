-- Prove2me | solution 1 for PositivityTheory.RgUd.Exp.Final.expBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T08:31:49.646584+00:00
-- url     : https://prove2.me/submissions/8b5a8b87-40e0-4e1e-a273-423636eb4c9f

import Definitions.hex_ba.hex_5c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralProd2
import Definitions.hex_6c.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_FirstPairExistence_ExistsPairFirst
import Definitions.hex_44.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_IrreducibleFactors_FactorIrr
import Definitions.hex_7c.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ContragredientSwap_IsIrreducibleOfContraSwap
import Definitions.hex_81.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ThetaProducts_ThetaProd
import Definitions.hex_c8.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterTheta_HasCentralCharCompThetaW
import Definitions.hex_8b.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_CentralCharacterZero_AsmCentralZero
import Definitions.hex_56.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ExpBoundOf
import Theorems.hex_65.hex_2c.Thm_PositivityTheory_RgUd_Exp_Comm_comm2Irr
import Theorems.hex_b1.hex_6a.Thm_PositivityTheory_RgUd_Exp_Fact_factorIrr
import Theorems.hex_c8.hex_a2.Thm_PositivityTheory_RgUd_Exp_Move2_moveFirst
import Theorems.hex_8e.hex_c8.Thm_PositivityTheory_RgUd_Exp_Move2_moveLast
import Theorems.hex_29.hex_79.Thm_PositivityTheory_RgUd_Exp_ThetaPf_thetaProd
import Theorems.hex_b9.hex_d1.Thm_PositivityTheory_RgUd_Exp_centralProd2
import Theorems.hex_ce.hex_d6.Thm_PositivityTheory_RgUd_Exp_expBound_of
import Theorems.hex_6f.hex_18.Thm_PositivityTheory_RgUd_Exp_thetaFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Exp PositivityTheory.RgUd.Exp.Final
open PositivityTheory.RgUd.Exp
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Exp.Final
theorem _root_.solution (hL : ExpLow k) : ExpBound k :=
  PositivityTheory.RgUd.Exp.expBound_of k
    (Move2.moveLast k (Fact.factorIrr k) (Comm.comm2Irr k)) (Move2.moveFirst k (Fact.factorIrr k) (Comm.comm2Irr k))
    (ThetaPf.thetaProd k) (thetaFacts k) (centralProd2 k) hL
end PositivityTheory.RgUd.Exp.Final
