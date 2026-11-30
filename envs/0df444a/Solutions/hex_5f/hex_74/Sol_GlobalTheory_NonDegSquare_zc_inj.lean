-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.zc_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:20:08.443564+00:00
-- url     : https://prove2.me/submissions/07e4bc2b-4abc-42dc-9865-1b4c55635263

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.NonDegSquare
variable {C : Type} [Field C] {σ τ : Type} {dd : ℕ}
namespace GlobalTheory.NonDegSquare
theorem _root_.solution (col : Fin 2) {a : Fin dd → MvPowerSeries τ C} (ha : Zc a) : Zc (inj col a) := fun x => by
  unfold inj
  split_ifs
  exacts [ha _, map_zero _]
end GlobalTheory.NonDegSquare
