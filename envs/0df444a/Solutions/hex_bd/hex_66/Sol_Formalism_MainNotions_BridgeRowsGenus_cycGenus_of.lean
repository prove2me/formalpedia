-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.cycGenus_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:31:30.415484+00:00
-- url     : https://prove2.me/submissions/1e327b13-1a79-43f8-9b62-f4ba6938ca92

import Definitions.hex_56.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocSplitType
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Theorems.hex_36.hex_e8.Thm_Formalism_MainNotions_BridgeRowsGenus_cyc_unimodAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
namespace Formalism.MainNotions.BridgeRowsGenus
theorem _root_.solution (hC : CycSplitAt) (hU : LocUnimod) (hS : LocSplitType) : CycGenus := by
  intro F E _ _ _ _ _ _ hc S T hT hT3 hsp L M hL hM
  refine ⟨hM.1, fun p hp => ?_⟩
  by_cases hTp : ((T : ℕ) : 𝓞 E) ∈ p
  · have a := hC F E hc S T hT hT3 hsp L hL p hp hTp
    have b := hC F E hc S T hT hT3 hsp M hM p hp hTp
    exact hS F E hc S L M hL.1 hM.1 hL.2.1 hM.2.1 p hp a.1 a.2 b.2
  · exact hU F E hc S L M hL.1 hM.1 p hp (cyc_unimodAt S.hT T L hL p hTp) (cyc_unimodAt S.hT T M hM p hTp)
end Formalism.MainNotions.BridgeRowsGenus
