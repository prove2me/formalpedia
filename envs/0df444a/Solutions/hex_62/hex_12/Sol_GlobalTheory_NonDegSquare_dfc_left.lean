-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.dfc_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:35.733542+00:00
-- url     : https://prove2.me/submissions/8b10ce68-620e-47d8-8e63-6fd38ad84e37

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_cd.hex_b7.Thm_GlobalTheory_NonDegSquare_h_zero_left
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
theorem _root_.solution {b c : Fin dd → MvPowerSeries τ C} (hb : Zc b) (hc : Zc c) : dfc Y 0 b c = 0 := by
  unfold dfc
  rw [h_zero_left Y hb, h_zero_left Y hc, h_zero_left Y (zc_law Y hb hc), add_zero, sub_zero]
end GlobalTheory.NonDegSquare
