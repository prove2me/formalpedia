-- Prove2me | solution 1 for GlobalTheory.NonDegSquare.law_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:20:05.878672+00:00
-- url     : https://prove2.me/submissions/0ad13895-58c5-4e4b-a017-b87039c994a0

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_8f.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawSelfConjugateSquar
import Definitions.hex_bc.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateFormalBiextensionSquare
import Theorems.hex_9b.hex_a5.Thm_GlobalTheory_NonDegSquare_zc_zero
import Theorems.hex_0c.hex_80.Thm_P2M_GlobalTheory_NonDegSquare_sb_zero__9b3a7b7ab321
import Theorems.hex_19.hex_10.Thm_GlobalTheory_RowLawSquare_sb_pt
import Theorems.hex_ae.hex_bf.Thm_GlobalTheory_RowLawSquare_substPointsPowerSeries_eval_two
import Theorems.hex_0c.hex_4d.Thm_GlobalTheory_RowLawSquare_zc1
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt
import Theorems.hex_86.hex_eb.Thm_P2M_GlobalTheory_RowLawSquare_sb_pt__081ed428b3ec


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
theorem _root_.solution : law Y (0 : Fin dd → MvPowerSeries τ C) 0 = 0 := by
  funext i
  have h := zc1 (zc_zero (C := C) (τ := τ) (κ := Fin dd))
  have e := congrArg (sb ![(0 : Fin dd → MvPowerSeries τ C)]) (Y.B.G.unit i)
  rw [substPointsPowerSeries_eval_two h zc_zero (zc_pt _), sb_zero' h, sb_pt' h] at e
  exact e.trans (sb_pt h 0 i)
end GlobalTheory.NonDegSquare
