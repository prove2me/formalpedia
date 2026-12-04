-- Prove2me | solution 1 for GlobalTheory.PlaceFinHt.finHt_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:12.587191+00:00
-- url     : https://prove2.me/submissions/4dc9cfca-b027-45d3-84e8-d00c2d83db9e

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_74.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FormalGroupLawChartFiniteHeightSpecialFibre
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_2b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalJetsReindexFin
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Definitions.hex_b0.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsLawOfOfMatch
import Definitions.hex_82.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FiniteHeightFormalGroupUniformisedModel
import Theorems.hex_27.hex_aa.Thm_GlobalTheory_PlaceFinHt_oact_natCast
import Theorems.hex_07.hex_5b.Thm_GlobalTheory_PlaceFinHt_exists_pow_le_of_isMapOf
import Theorems.hex_86.hex_88.Thm_GlobalTheory_LinkLaw_linkLaw
import Theorems.hex_53.hex_ff.Thm_GlobalTheory_PowGerm_starSt
import Theorems.hex_fe.hex_23.Thm_GlobalTheory_PowGerm_univConv
import Theorems.hex_07.hex_37.Thm_GlobalTheory_PowGerm_univSt_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.PlaceFinHt
namespace GlobalTheory.PlaceFinHt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y), Good3 C → ∀ B : FB T.V (chD C.ch) (𝓞 E), IsBT C B → FinHt B := by
  intro E _ _ _ H Dw l Xo c inst hstar
  obtain rfl := GlobalTheory.PowGerm.starSt E H inst hstar
  letI := H.starRing
  intro T io y C hC B hB N hN
  obtain ⟨-, P, -⟩ := hC
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
  obtain ⟨x, hx, hm⟩ := GlobalTheory.PowGerm.univConv T.V C.I.G.G _ C.xT
    (GlobalTheory.PowGerm.univSt_holds E H Dw l Xo c T io y C) _ (GlobalTheory.PowGerm.oneCol _)
  have hc := C.chartT
  have hf := C.frameT
  rw [← h1, ← h2] at hc
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6] at hf
  have hl := (GlobalTheory.LinkLaw.linkLaw E H T.V C.I.G _ B C.tgT C.xT C.eT C.wPT hc hf C.primT x hx hm).2 (N : 𝓞 E)
  rw [oact_natCast] at hl
  exact exists_pow_le_of_isMapOf T.V C.I.G.G P.D P.A P.U.toUnifPre _ x hx N hN _ hl
end GlobalTheory.PlaceFinHt
