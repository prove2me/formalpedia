-- Prove2me | solution 1 for GlobalTheory.T.snc_chart_equations_differ_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T14:05:04.929322+00:00
-- url     : https://prove2.me/submissions/8e8316f1-7e22-49bd-afb4-20f67276a991

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_a5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncChartEquationsDifferUnit
import Definitions.hex_96.hex_25.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_SncChartEquationsDifferUnit
import Theorems.hex_99.hex_67.Thm_GlobalTheory_LogPair_sncChart_germ_eqn_unit
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {R : Type} [CommRing R] {Y : Scheme.{0}} (g : Y ⟶ Sp R) {n s : ℕ} (L : Fin s → LB Y) (σ : ∀ i, (L i).Sec), (∀ i, (L i).IsLB) → ∀ (C C' : SncChart g n L σ) (y : Y) (hy : y ∈ C.U) (hy' : y ∈ C'.U) (c : Fin s), ∃ v : (Y.presheaf.stalk y)ˣ, (Y.presheaf.germ C.U y hy).hom ((C.e c).elim 1 C.t) = v * (Y.presheaf.germ C'.U y hy').hom ((C'.e c).elim 1 C'.t) := by
  first | exact @_root_.GlobalTheory.LogPair.sncChart_germ_eqn_unit | exact _root_.GlobalTheory.LogPair.sncChart_germ_eqn_unit | (intros; apply _root_.GlobalTheory.LogPair.sncChart_germ_eqn_unit <;> assumption)
end _root_.GlobalTheory.T
