-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.zc_kp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:20:35.967338+00:00
-- url     : https://prove2.me/submissions/85d7b4dc-ec71-40ac-b7ba-3e800d17b7cf

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_63.hex_b0.Thm_GlobalTheory_NonDegSquare_cc_kill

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
theorem _root_.solution (e : σ ↪ τ) {κ : Type} {a : κ → MvPowerSeries τ C} (ha : Zc a) : Zc (kp e a) :=
  fun k => cc_kill e (ha k)
end GlobalTheory.NonDegSquare
