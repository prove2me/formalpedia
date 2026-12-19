-- Prove2me | solution 1 for PositivityTheory.RgUd.All.bernsteinUnitaryProductIrreducible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:28:45.741681+00:00
-- url     : https://prove2.me/submissions/ebb78dc8-920b-4356-b012-795109272466

import Definitions.hex_c4.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_FrobeniusReciprocity_LocStep
import Definitions.hex_73.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceFormAlt
import Definitions.hex_65.hex_b9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TraceDistributionsGL_ThmA
import Definitions.hex_98.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnitaryLattices_DerivPos
import Definitions.hex_d5.hex_54.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_BernOf
import Definitions.hex_b4.hex_df.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_ComplementarySeries_HighestDerivativeProducts_HighestDerivProd
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_57.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_BernsteinExponentBounds_BernAll
import Theorems.hex_64.hex_11.Thm_PositivityTheory_RgUd_All_bernAt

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
theorem _root_.solution : GlobalTheory.Published.BernsteinUnitaryProductIrreducible := fun k _ _ _ _ => bernAt k
end PositivityTheory.RgUd.All
