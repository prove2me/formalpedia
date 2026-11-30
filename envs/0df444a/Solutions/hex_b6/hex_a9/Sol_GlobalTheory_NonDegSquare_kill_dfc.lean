-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.kill_dfc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:06:39.709513+00:00
-- url     : https://prove2.me/submissions/09136593-a6ac-4871-9836-87b5dc3632d3

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_fc.hex_97.Thm_GlobalTheory_NonDegSquare_killCompl_substPointsPowerSeries_two
import Theorems.hex_da.hex_2c.Thm_GlobalTheory_NonDegSquare_kp_law
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_RowLawSquare_zc_law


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) {σ τ : Type}
namespace GlobalTheory.NonDegSquare
theorem _root_.solution (e : σ ↪ τ) {a b c : Fin dd → MvPowerSeries τ C} (ha : Zc a) (hb : Zc b) (hc : Zc c) :
    killCompl e (dfc Y a b c) = dfc Y (kp e a) (kp e b) (kp e c) := by
  unfold dfc
  rw [map_sub, map_add, killCompl_substPointsPowerSeries_two e ha hb, killCompl_substPointsPowerSeries_two e ha hc, killCompl_substPointsPowerSeries_two e ha (zc_law Y hb hc), kp_law Y e hb hc]
end GlobalTheory.NonDegSquare
