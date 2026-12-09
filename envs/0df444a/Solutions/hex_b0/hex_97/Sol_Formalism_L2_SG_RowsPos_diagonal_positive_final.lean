-- Prove2me | solution 1 for Formalism.L2.SG.RowsPos.diagonal_positive_final
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T20:37:39.108113+00:00
-- url     : https://prove2.me/submissions/3124bd25-3af0-4440-978a-a833fd5860bf

import Mathlib
import Definitions.hex_b1.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfType
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Definitions.hex_3a.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PairsDegCutCOfSteps
import Definitions.hex_88.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowsPos
import Theorems.hex_3e.hex_3b.Thm_Formalism_L2_SG_RowsPos_diagLP_of_rows
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_4f.Thm_Formalism_FourierDecayAlt_P_equal_index
import Theorems.hex_56.hex_5a.Thm_Formalism_FourierDecayAlt_P_pair_bound_abstract
import Theorems.hex_35.hex_7f.Thm_Formalism_FourierDecayAlt_P_pair_split_alt
import Theorems.hex_bd.hex_43.Thm_Formalism_FourierDecayAlt_P_price_of_index
import Theorems.hex_db.hex_34.Thm_Formalism_FourierDecayAlt_P_subfamilyAlt
import Theorems.hex_70.hex_75.Thm_Formalism_L2_SG_Closed_TermsGGBound_holds
import Theorems.hex_27.hex_ed.Thm_Formalism_L2_SG_KappaOffDiagonal_corankPosC_holds
import Theorems.hex_22.hex_99.Thm_Formalism_L2_SG_Pf_diagNumC_holds
import Theorems.hex_bd.hex_54.Thm_Formalism_L2_SG_RowsConc_idOneC_holds
import Theorems.hex_95.hex_56.Thm_Formalism_L2_SG_RowsConc_normExpSatTied_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.MainNotions.S.Cnt Formalism.MainNotions.KappaEndpoints Formalism.L2.SG.KappaOffDiagonal Formalism.L2.SG.RowsConc Formalism.FourierDecayAlt
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsPos
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.RowsPos
theorem _root_.solution (hNG : RowNGP) (hM : RowMainEqP) : DiagLP :=
  diagLP_of_rows Formalism.FourierDecayAlt.P.pair_bound_abstract Formalism.FourierDecayAlt.P.price_of_index Formalism.FourierDecayAlt.P.equal_index
    Formalism.FourierDecayAlt.P.pair_split_alt Formalism.FourierDecayAlt.P.subfamilyAlt Formalism.L2.SG.Closed.TermsGGBound_holds
    normExpSatTied_holds Formalism.L2.SG.KappaOffDiagonal.corankPosC_holds idOneC_holds hNG hM Formalism.L2.SG.Pf.diagNumC_holds
end Formalism.L2.SG.RowsPos
