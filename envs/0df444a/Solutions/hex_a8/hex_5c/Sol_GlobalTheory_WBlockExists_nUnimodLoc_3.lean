-- Prove2me | solution 3 for GlobalTheory.WBlockExists.nUnimodLoc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T04:24:53.527398+00:00
-- url     : https://prove2.me/submissions/8a017419-4bab-49d4-9573-4aa8e5629961

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_0e.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFromLoc
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps
import Definitions.hex_be.hex_72.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotProdK
import Definitions.hex_46.hex_5d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_NUnimodLoc
import Definitions.hex_9a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GapBigOfComparison
import Definitions.hex_c0.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WlocExistsReal
import Definitions.hex_de.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RealPlaceFunctionBlockExistsOfBesselCoef
import Theorems.hex_f8.hex_29.Thm_Formalism_L2_SG_Closed_NUnimodLoc_holds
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
theorem _root_.solution : Formalism.L2.SG.Pf.WFL.NUnimodLoc := by
  first
  | exact Formalism.L2.SG.Closed.NUnimodLoc_holds
  | (intros; exact Formalism.L2.SG.Closed.NUnimodLoc_holds)
  | (apply Formalism.L2.SG.Closed.NUnimodLoc_holds <;> first | assumption | infer_instance)
