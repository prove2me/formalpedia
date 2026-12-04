-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.regrouping_of_closed_lemmas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:26:50.911653+00:00
-- url     : https://prove2.me/submissions/9b194238-0df3-45cb-acf3-f29205bc5fb7

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_72.hex_f2.Thm_P2M_Formalism_L2_SG_Pf_RegroupPf_regroupC_of___86fa13cb1e7c
import Theorems.hex_15.hex_5a.Thm_Formalism_L2_SG_Pf_RegroupPf_orbitUnfoldC_of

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
theorem _root_.solution (hW : PhWellDefC) (hU : ColUniqC) (hC : ColCoverC) (hS : SlabAbsC) (hO : OrbitAlgC) :
    Formalism.L2.SG.Pf.Slab.RegroupC := regroupC_of'' hW hU hC hS (orbitUnfoldC_of hW hO)
end Formalism.L2.SG.Pf.RegroupPf
