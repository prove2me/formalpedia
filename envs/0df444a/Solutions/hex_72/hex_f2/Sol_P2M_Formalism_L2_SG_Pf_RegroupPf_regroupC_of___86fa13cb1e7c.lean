-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_RegroupPf_regroupC_of___86fa13cb1e7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:14:01.630145+00:00
-- url     : https://prove2.me/submissions/3f134167-3f94-4c43-8b37-0ffc1e3bfe8f

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_e5.hex_9a.Thm_P2M_Formalism_L2_SG_Pf_RegroupPf_regroupC_of__8d7fe731be56
import Theorems.hex_ee.hex_d5.Thm_Formalism_L2_SG_Pf_RegroupPf_supportReindexC_of
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (hW : PhWellDefC) (hU : ColUniqC) (hC : ColCoverC) (h2 : SlabAbsC) (h3 : OrbitUnfoldC) :
    Formalism.L2.SG.Pf.Slab.RegroupC := regroupC_of' hW (supportReindexC_of hU hC) h2 h3
end Formalism.L2.SG.Pf.RegroupPf
