-- Prove2me | solution 1 for Formalism.L2.SG.DataCut.rowsInputP_of_termsFinite_sig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T16:20:25.126096+00:00
-- url     : https://prove2.me/submissions/bdfe8278-e506-4578-928e-01c78efdfdd9

import Mathlib
import Definitions.hex_6b.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataClose
import Definitions.hex_cf.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBPf
import Definitions.hex_39.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowsInputPOfTermsFiniteSig
import Theorems.hex_42.hex_5d.Thm_Formalism_L2_SG_DataCut_rowsDomAtP_of
import Theorems.hex_a6.hex_ce.Thm_Formalism_L2_SG_DataCut_rowsInputP_of
import Theorems.hex_04.hex_0e.Thm_Formalism_L2_SG_Closed_ScalarEquivG_holds
import Theorems.hex_62.hex_72.Thm_Formalism_L2_SG_Closed_ScalarRepFree_holds
import Theorems.hex_41.hex_c4.Thm_Formalism_L2_SG_DataCut_rowsFinAt_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.DataCut
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.FourierDecayAlt Formalism.L2.SG.DataInst
open Classical ValuativeRel
open scoped ComplexOrder
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.DataCut
theorem _root_.solution (hN : SupportG.NormProd D) (hTU : TopUnram D) (hRD : RowsDatumP D)
    (hTF : ∀ u u' : D.what₂.Word, TermDef.TermsAtFinite D u u') (hsig : (VS D).SigOK) : RowsInputP D :=
  rowsInputP_of Formalism.L2.SG.Closed.ScalarEquivG_holds
    (fun u u' => Formalism.L2.SG.Closed.ScalarRepFree_holds (D := D) (u := u) (u' := u'))
    (rowsFinAt_of hTF hsig) (rowsDomAtP_of hN hTU hRD hTF hsig)
end Formalism.L2.SG.DataCut
