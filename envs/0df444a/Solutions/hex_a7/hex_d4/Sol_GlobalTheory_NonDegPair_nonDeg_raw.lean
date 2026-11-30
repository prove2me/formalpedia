-- Prove2me | solution 1 for GlobalTheory.NonDegPair.nonDeg_raw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:29:38.283143+00:00
-- url     : https://prove2.me/submissions/6e4778b4-accb-42a0-be3a-ab9b4740f612

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_e9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IsIntegralGaugedFormalGroupLawPairData
import Definitions.hex_a9.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_AddCurveStableOfIntegralGaugedFormalGroupLaw
import Definitions.hex_ba.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HasGaugeAdjointLieProjectorsPairDataStatement
import Definitions.hex_d7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RawChartTangentMaximalIdealOfNonDegenerateStatement
import Definitions.hex_5c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NonDegenerateAndRowConditionTwoPairsOfPlaces
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_NonDegPair_zc_cvAt
import Theorems.hex_f3.hex_d7.Thm_GlobalTheory_NonDegPair_formalGroupCocycleLinearTerm_eq_chartLinear
import Theorems.hex_55.hex_76.Thm_GlobalTheory_NonDegPair_cob_eq
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5b.hex_47.Thm_GlobalTheory_RowLawPair_formalAdd_eq_law
import Theorems.hex_df.hex_6e.Thm_GlobalTheory_RowLawSquare_intS_X
import Theorems.hex_f0.hex_db.Thm_GlobalTheory_RowLawSquare_intS_subst
import Theorems.hex_a6.hex_7d.Thm_GlobalTheory_RowLawSquare_zc_pt
import Theorems.hex_df.hex_0f.Thm_GlobalTheory_RowLaw_AddCurve_intS_subst
import Theorems.hex_ba.hex_46.Thm_GlobalTheory_RowLaw_CvEnd_intS_subst
import Theorems.hex_0f.hex_52.Thm_GlobalTheory_RowVal_intS_X
import Theorems.hex_74.hex_ce.Thm_GlobalTheory_RowVal_intS_subst
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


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
theorem _root_.solution (h : NDG Y) : NonDeg (Y.raw p) V := by
  rintro γ hγ hu hadd ⟨b, hb, hcob⟩
  refine h γ hγ hu (fun i μ h0 h1 => ?_) ⟨toOne b, intS_subst V (zc_pt 0) (fun _ => intS_X V _) hb, fun μ => ?_⟩
  · have e := hadd i μ h0 h1
    rw [formalAdd_eq_law Y p (zc_cvAt hγ 0) (zc_cvAt hγ 1)] at e
    have e2 : (fun q : Fin 2 × Fin dd => cvAt (X q.1 : MvPowerSeries (Fin 2) C) (γ q.2)) =
        fun q : Fin 2 × Fin dd => ![fun j => cvAt (X 0 : MvPowerSeries (Fin 2) C) (γ j),
          fun j => cvAt (X 1 : MvPowerSeries (Fin 2) C) (γ j)] q.1 q.2 := by
      funext ⟨s, x⟩
      fin_cases s <;> rfl
    rw [e2]
    exact e
  · have e := hcob μ
    rwa [formalGroupCocycleLinearTerm_eq_chartLinear, cob_eq] at e
end GlobalTheory.NonDegPair
