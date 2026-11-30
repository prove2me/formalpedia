-- Prove2me | solution 1 for GlobalTheory.NonDegPair.cob_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:21.177385+00:00
-- url     : https://prove2.me/submissions/77780ea2-654f-4eef-986a-5476c6152cc2

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairData
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_ba.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsPairDataStatement
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerateStatement
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateAndRowConditionTwoPairsOfPlaces
import Theorems.hex_de.hex_59.Thm_GlobalTheory_NonDegPair_sb_toOne
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_1f.hex_85.Thm_GlobalTheory_PlaceProj_IsLim_ev
import Theorems.hex_5b.hex_47.Thm_GlobalTheory_RowLawPair_formalAdd_eq_law
import Theorems.hex_58.hex_2a.Thm_GlobalTheory_RowLawPair_zc_gp
import Theorems.hex_5e.hex_32.Thm_GlobalTheory_RowLawSquare_zc_gp
import Theorems.hex_a3.hex_b6.Thm_GlobalTheory_RowLawSquare_zc_law
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt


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
open GlobalTheory GlobalTheory.NonDegPair
open scoped BigOperators
open MvPowerSeries Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.RowLawSquare GlobalTheory.RowLawPair
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] {dd : ℕ}
variable [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] (Y : FBChart C V O dd)
  {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] (p : PairData Y d I)
namespace GlobalTheory.NonDegPair
theorem _root_.solution (b : MvPowerSeries (Fin dd) C) : cob (Y.raw p) b =
    ev (n := 2) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1)] (toOne b) - ev (n := 2) ![pt C dd 0] (toOne b) -
      ev (n := 2) ![pt C dd 1] (toOne b) := by
  unfold cob
  rw [formalAdd_eq_law Y p (GlobalTheory.RowLawPair.zc_gp 0) (GlobalTheory.RowLawPair.zc_gp 1),
    ← sb_toOne (zc_law Y (GlobalTheory.RowLawPair.zc_gp 0) (GlobalTheory.RowLawPair.zc_gp 1)),
    ← sb_toOne (GlobalTheory.RowLawPair.zc_gp 0), ← sb_toOne (GlobalTheory.RowLawPair.zc_gp 1)]
  rfl
end GlobalTheory.NonDegPair
