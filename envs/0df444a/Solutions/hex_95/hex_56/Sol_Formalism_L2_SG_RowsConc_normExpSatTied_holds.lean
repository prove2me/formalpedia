-- Prove2me | solution 1 for Formalism.L2.SG.RowsConc.normExpSatTied_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:52:30.043934+00:00
-- url     : https://prove2.me/submissions/5051dc29-8517-4684-9647-7c3b6eb85b80

import Mathlib
import Definitions.hex_8e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCL
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Theorems.hex_47.hex_79.Thm_Formalism_L2_SG_Closed_AbsConvC_outright
import Theorems.hex_4b.hex_f2.Thm_Formalism_L2_SG_Closed_AmpWellDefC_holds
import Theorems.hex_02.hex_b0.Thm_Formalism_L2_SG_Closed_FoldOKC_outright
import Theorems.hex_28.hex_9f.Thm_Formalism_L2_SG_Closed_FundExistsC_holds
import Theorems.hex_f3.hex_ec.Thm_Formalism_L2_SG_Closed_OOFundIndepC_holds
import Theorems.hex_b1.hex_fb.Thm_Formalism_L2_SG_Closed_OOIntAllC_outright
import Theorems.hex_91.hex_dd.Thm_Formalism_L2_SG_Pf_positive_definite_isomorphism
import Theorems.hex_1c.hex_21.Thm_Formalism_L2_SG_RowsConc_absConvTied_of_full
import Theorems.hex_7c.hex_5d.Thm_P2M_Formalism_L2_SG_NormCut_normExpSatC__of_PD_78e0494d90b5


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsConc
namespace Formalism.L2.SG.RowsConc
theorem _root_.solution : NormExpSatTied := by
  intro D X Y u u' hT
  have hF := Formalism.L2.SG.Closed.FundExistsC_holds D X Y u u'
  have hO : ∀ w, Formalism.L2.SG.WuDecay.FoldOK X w Y.hK :=
    fun w => Formalism.L2.SG.Closed.FoldOKC_outright D X Y w hT.1 hT.2.2.2.2.1
  have hI := Formalism.L2.SG.Closed.OOIntAllC_outright D X Y u u' (hO u) (hO u') hF
  have hAbs := absConvTied_of_full Formalism.L2.SG.Closed.FoldOKC_outright Formalism.L2.SG.Closed.FundExistsC_holds
    Formalism.L2.SG.Closed.OOIntAllC_outright Formalism.L2.SG.Closed.AbsConvC_outright D X Y u u' hT
  exact Formalism.L2.SG.NormCut.normExpSatC'_of_PD (fun D => Formalism.L2.SG.Pf.positive_definite_isomorphism D) D X Y u u' hI
    (Formalism.L2.SG.Closed.AmpWellDefC_holds D X Y u u' hI) (Formalism.L2.SG.Closed.OOFundIndepC_holds D X Y u u' hF hI) hAbs
end Formalism.L2.SG.RowsConc
