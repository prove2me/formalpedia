-- Prove2me | solution 1 for Formalism.L2.SG.DataCut.rowsInputP_of_normProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:18:50.24901+00:00
-- url     : https://prove2.me/submissions/2d599af8-b580-4d33-9599-ec9f1f8b0da7

import Mathlib
import Definitions.hex_6b.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DataClose
import Definitions.hex_cf.hex_37.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumBPf
import Definitions.hex_39.hex_47.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowsInputPOfTermsFiniteSig
import Theorems.hex_bb.hex_12.Thm_Formalism_L2_SG_DataCut_rowsInputP_of_normProd_topUnram
import Theorems.hex_5c.hex_0a.Thm_Formalism_L2_SG_Pf_topUnram_holds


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
theorem _root_.solution (hN : Formalism.L2.SG.SupportG.NormProd D) (hRD : RowsDatumP D) : RowsInputP D :=
  rowsInputP_of_normProd_topUnram hN (Formalism.L2.SG.Pf.topUnram_holds D) hRD
end Formalism.L2.SG.DataCut
