-- Prove2me | solution 2 for GlobalTheory.HWL.Coord.continuous_Lg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T06:33:34.244017+00:00
-- url     : https://prove2.me/submissions/3aff1c16-4d7a-4317-a2e4-8803326939e4

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocPrimeVNormalised
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_34.hex_be.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGammaLayerPadicCoordinates
import Theorems.hex_dd.hex_63.Thm_GlobalTheory_HWL_Coord_norm_coe_unit
import Theorems.hex_54.hex_e3.Thm_GlobalTheory_PadicLogUnits_logZl_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Coord
variable {l : ℕ} [hl : Fact l.Prime]
namespace GlobalTheory.HWL.Coord
theorem _root_.solution : Continuous (large₂ (l := l)) :=
  (GlobalTheory.PadicLogUnits.logZl_hom l).2.1.comp_continuous
    (continuous_subtype_val.comp (Units.continuous_val (M := ℤ_[l]))) norm_coe_unit
end GlobalTheory.HWL.Coord
