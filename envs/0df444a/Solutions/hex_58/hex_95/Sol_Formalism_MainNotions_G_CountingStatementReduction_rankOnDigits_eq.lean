-- Prove2me | solution 1 for Formalism.MainNotions.G.CountingStatementReduction.rankOnDigits_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:34:25.195784+00:00
-- url     : https://prove2.me/submissions/8a16616b-201d-46de-9a67-4a71da6c2b37

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction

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
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
attribute [local semireducible] uS

namespace Formalism.MainNotions.G.CountingStatementReduction
theorem _root_.solution (aT' : Fin X.L.n' → ℕ) (rz ry : Fin X.s → Fin (X.r + 1) → ℕ) :
    Formalism.MainNotions.ColumnSystems.rankOnDigits X.O C0 CE1 CE2 (X.LA aT') X.j X.m rz ry =
      clSum C0 CE1 CE2 X (bRank C0 CE1 CE2 X (segATop X.L.TT aT' X.j) (segAPlus X.L.TT aT' X.j))
        (segATop X.L.TT aT' X.j) (rz, ry) := rfl
end Formalism.MainNotions.G.CountingStatementReduction
