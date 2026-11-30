-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.positivity_condition_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:16:32.29941+00:00
-- url     : https://prove2.me/submissions/a1c854e7-b71d-4255-82c2-6251bd112b2e

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Theorems.hex_47.hex_6b.Thm_Formalism_MainNotions_G_CountingStatementReduction_positivity_condition_holds
import Theorems.hex_0e.hex_d6.Thm_Formalism_MainNotions_G_CountingStatementReduction_thr_of_ge
import Theorems.hex_86.hex_61.Thm_Formalism_MainNotions_G_GLWeightTheory_positivity_condition_holds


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
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (D : Formalism.BasicNotions.D7) :
    TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc => ∀ X : flipOneThree.Inst, adm1 D C0 CYb Cde Ck CD Cb CE1 CE2 Cc X :=
  thr_of_ge fun C0 CYb Cde Ck CD Cb CE1 CE2 Cc h1 h2 h3 X => positivity_condition_holds D C0 CYb Cde Ck CD Cb CE1 CE2 Cc h1 h2 h3 X
end Formalism.MainNotions.G.CountingStatementReduction
