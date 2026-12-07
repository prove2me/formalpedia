-- Prove2me | solution 1 for GlobalTheory.T.exists_finiteExt_uniformisedChart_rationalTorsion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-07T03:00:09.457695+00:00
-- url     : https://prove2.me/submissions/17962be9-a32a-4115-9c0e-3bcb4d0ff5b4

import Mathlib
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtUniformisedChartRationalTorsion
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_e7.hex_42.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteExtUniformisedChartRationalTorsionStatement
import Theorems.hex_1c.hex_de.Thm_GlobalTheory_PlacePrep_exists_good_chart_allRat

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
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) [StarRing (𝓞 E)], (∀ a : 𝓞 E, star a = H.bar a) → ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io), T.FinRes → ∀ M : ℕ, 0 < M → ∃ (T' : CDVR) (iT : T.Fr →+* T'.Fr) (e : ℕ) (y' : IntFr Xo c T' (iT.comp io)) (C' : IntegralChartA3 Xo c T' (iT.comp io) y'), IsExt y iT e y' ∧ T'.FinRes ∧ Good3 C' ∧ AllRat Xo (xOf y') M := by
  first | exact @GlobalTheory.PlacePrep.exists_good_chart_allRat | exact GlobalTheory.PlacePrep.exists_good_chart_allRat | (intros; apply GlobalTheory.PlacePrep.exists_good_chart_allRat <;> assumption)
