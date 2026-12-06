-- Prove2me | solution 2 for GlobalTheory.WBlockExists.nUnimodLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:31:24.831616+00:00
-- url     : https://prove2.me/submissions/bba757d1-7507-4c90-b1b4-fd9dc3e5d6cf

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_0e.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFromLoc
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_46.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NUnimodLoc
import Definitions.hex_9a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapBigOfComparison
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WlocExistsReal
import Definitions.hex_de.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFunctionBlockExistsOfBesselCoef
import Theorems.hex_25.hex_b4.Thm_PI_ScPiBuildW_Loc_LocFrame_wf
import Theorems.hex_af.hex_07.Thm_n_unimodular_local


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.SplitPrimeNormLemmas
open GlobalTheory GlobalTheory.WBlockExists
namespace GlobalTheory.WBlockExists
theorem _root_.solution : Formalism.L2.SG.Pf.WFL.NUnimodLoc := by
  intro k r ε e f wf z0 z c hF hc hz
  exact n_unimodular_local k r ε e f wf z0 z c
    ⟨hF.ee, hF.ff, hF.ef, hF.ez, hF.fz, hF.zz, hF.ww, hF.ew, hF.fw, hF.zw⟩ hc hz
end GlobalTheory.WBlockExists
