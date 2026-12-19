-- Prove2me | solution 1 for PositivityTheory.RgUd.expBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:35:15.688068+00:00
-- url     : https://prove2.me/submissions/8c9deb1a-cb1b-4205-9744-72414ce5370c

import Definitions.hex_15.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_BesselSum
import Definitions.hex_df.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCell
import Definitions.hex_56.hex_b4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_GenericIrreducibility_ExpBoundOf
import Definitions.hex_17.hex_56.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_ExpBound
import Theorems.hex_e1.hex_dd.Thm_PositivityTheory_RgUd_CellA_openCell
import Theorems.hex_95.hex_82.Thm_PositivityTheory_RgUd_CellE_expLow
import Theorems.hex_47.hex_79.Thm_PositivityTheory_RgUd_Cell_expLow
import Theorems.hex_0d.hex_2e.Thm_PositivityTheory_RgUd_Cell_openCell
import Theorems.hex_b8.hex_26.Thm_PositivityTheory_RgUd_Exp_Final_expBound_of
import Theorems.hex_ce.hex_d6.Thm_PositivityTheory_RgUd_Exp_expBound_of
import Theorems.hex_ff.hex_d2.Thm_PositivityTheory_RgUd_Form_Final_besselSum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd
namespace PositivityTheory.RgUd
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] : ExpBound k :=
  Exp.Final.expBound_of k (Cell.expLow k (Form.Final.besselSum k) (Cell.openCell k))
end PositivityTheory.RgUd
