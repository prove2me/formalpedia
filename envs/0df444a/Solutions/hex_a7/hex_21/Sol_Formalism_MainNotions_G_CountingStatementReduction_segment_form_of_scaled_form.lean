-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.segment_form_of_scaled_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T11:27:26.13816+00:00
-- url     : https://prove2.me/submissions/57a0c0d8-f72c-41b2-ab2c-41669a1c1f3b

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_eb.hex_3b.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanBox_mono
import Theorems.hex_ab.hex_24.Thm_Formalism_MainNotions_G_CountingStatementReduction_mean_of_classes
import Theorems.hex_9f.hex_d4.Thm_Formalism_MainNotions_G_CountingStatementReduction_shareB_eq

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
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) (C0 CYb Cde Ck CD Cb CE1 CE2 Cc C : ℝ) (X : flipOneThree.Inst)
    (h11 : adm11 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X) (hrk : RestRk C0 CE1 CE2 X)
    (h : ScaledSegmentRemaining C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X) : BlockFormSegmentRemaining C0 CYb Cde Ck CD Cb CE1 CE2 Cc C X := by
  intro hH hY
  obtain ⟨g, ε, K, hε, hK, hb, hg, hC5, hFlat⟩ := h hH hY
  refine ⟨g, hg, ?_⟩
  have hm := mean_of_classes hH h11 (fun aTop => kept_finite X.p X.r (X.S C0 CE1 CE2) aTop) g ε K hε hK hC5 hFlat
  refine le_trans (meanBox_mono X _ _ fun aTop ha aPlus hp => le_of_eq ?_) (hm.trans hb)
  exact shareB_eq hrk g aTop ha aPlus hp
end Formalism.MainNotions.G.CountingStatementReduction
