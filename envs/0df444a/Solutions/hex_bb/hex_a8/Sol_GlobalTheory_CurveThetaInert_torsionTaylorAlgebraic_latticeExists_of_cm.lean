-- Prove2me | solution 1 for GlobalTheory.CurveThetaInert.torsionTaylorAlgebraic_latticeExists_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T08:14:09.107836+00:00
-- url     : https://prove2.me/submissions/7978a410-70b1-4151-9915-78e639c2b7ac

import Mathlib
import Definitions.hex_4f.hex_bd.Def_Formalism_LocalToGlobal_TorsionIntegrality_CMGoodModels_Statement
import Definitions.hex_99.hex_73.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsRepDict
import Definitions.hex_6c.hex_14.Def_Formalism_LocalToGlobal_InertKernelTheory_GenusOneModelExistsLattice
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_dc.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementAlgT
import Definitions.hex_83.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AlgTAll
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsRingEquivTranscendental
import Definitions.hex_56.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CurveDictOfCm
import Definitions.hex_86.hex_a4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgStatus
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
import Definitions.hex_61.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TorsionTaylorAlgebraicLatticeExistsOfCm
import Theorems.hex_cd.hex_44.Thm_GlobalTheory_CurveDictionary_curveDict_of_cm
import Theorems.hex_40.hex_79.Thm_GlobalTheory_InertGenusOne_datum_exists_lattice
import Theorems.hex_72.hex_d3.Thm_GlobalTheory_ThLoc_Alg_algTAll
import Theorems.hex_aa.hex_bd.Thm_GlobalTheory_ThLoc_algTAll
import Theorems.hex_21.hex_d5.Thm_ReciprocityTheory_ChartRestriction_L1_cm4
import Theorems.hex_7e.hex_21.Thm_ReciprocityTheory_ChartRestriction_L1_cmIntegralityThree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CurveThetaInert
namespace GlobalTheory.CurveThetaInert
theorem _root_.solution (h2 : Formalism.L2.Th1.CM.CM2) :
    Formalism.L2.KerInert.AlgTAll ∧ Formalism.L2.KerInert.GenusOneModelExistsLattice ∧ Formalism.L2.KerInert.Rep.CurveDict :=
  ⟨GlobalTheory.ThLoc.algTAll,
    GlobalTheory.InertGenusOne.datum_exists_lattice h2 ReciprocityTheory.ChartRestriction.L1.cmIntegralityThree ReciprocityTheory.ChartRestriction.L1.cm4,
    GlobalTheory.CurveDictionary.curveDict_of_cm h2 ReciprocityTheory.ChartRestriction.L1.cmIntegralityThree ReciprocityTheory.ChartRestriction.L1.cm4⟩
end GlobalTheory.CurveThetaInert
