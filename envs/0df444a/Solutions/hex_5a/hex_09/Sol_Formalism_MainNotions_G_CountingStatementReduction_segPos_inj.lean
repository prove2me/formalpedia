-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.segPos_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:20:40.701592+00:00
-- url     : https://prove2.me/submissions/7c1b8491-e350-4c47-8a31-b366cb4ad6fc

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_08.hex_fb.Thm_Formalism_MainNotions_G_CountingStatementReduction_posAdd_inj
import Theorems.hex_d4.hex_fd.Thm_Formalism_MainNotions_G_CountingStatementReduction_segG_le
import Theorems.hex_39.hex_f1.Thm_Formalism_MainNotions_G_CountingStatementReduction_segDists_mem
import Theorems.hex_16.hex_52.Thm_Formalism_MainNotions_G_CountingStatementReduction_segDists_nodup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
variable {n' : ℕ}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (TT : Finset (Fin n')) (j : Fin (numSeg TT)) : Function.Injective (segPos TT j) := by
  intro i i' h
  unfold segPos at h
  have h1 := posAdd_inj _ _ _ ((segDists_mem TT j i).2.trans_le (segG_le TT j))
    ((segDists_mem TT j i').2.trans_le (segG_le TT j)) h
  exact (List.Nodup.get_inj_iff (segDists_nodup TT j)).1 h1
end Formalism.MainNotions.G.CountingStatementReduction
