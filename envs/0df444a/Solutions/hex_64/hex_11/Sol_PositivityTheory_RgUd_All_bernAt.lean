-- Prove2me | solution 1 for PositivityTheory.RgUd.All.bernAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:09:51.535485+00:00
-- url     : https://prove2.me/submissions/7a35e527-2c49-4e52-abd5-11d0eac85b6b

import Definitions.hex_c4.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_LocStep
import Definitions.hex_73.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceFormAlt
import Definitions.hex_65.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_ThmA
import Definitions.hex_98.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerivPos
import Definitions.hex_d5.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_BernOf
import Definitions.hex_b4.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_HighestDerivativeProducts_HighestDerivProd
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_57.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_BernAll
import Theorems.hex_31.hex_6b.Thm_PositivityTheory_RgUd_All_thmB
import Theorems.hex_d7.hex_56.Thm_Formalism_HermitianLatticeCounting_Final_LocalIntegralStructure_thmB
import Theorems.hex_39.hex_e5.Thm_GlobalTheory_RgGu_Leib_Hand_leibnizOrd
import Theorems.hex_44.hex_fd.Thm_PositivityTheory_RgUd_AB_Final_thmB
import Theorems.hex_d9.hex_06.Thm_PositivityTheory_RgUd_AB_Pf_thmB
import Theorems.hex_34.hex_12.Thm_PositivityTheory_RgUd_Form_U_Final_derivPos
import Theorems.hex_05.hex_01.Thm_PositivityTheory_RgUd_Form_U_Final_derivTop
import Theorems.hex_ae.hex_7b.Thm_PositivityTheory_RgUd_Prod_Final_bern_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.All
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.All
theorem _root_.solution : BernAt k :=
  Prod.Final.bern_of k (Form.U.Final.derivTop k (thmB k)) (Form.U.Final.derivPos k (thmB k))
    (GlobalTheory.RgGu.Leib.Hand.leibnizOrd k)
end PositivityTheory.RgUd.All
