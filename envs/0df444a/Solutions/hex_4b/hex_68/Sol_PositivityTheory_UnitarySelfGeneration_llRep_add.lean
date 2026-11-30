-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.llRep_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:46:12.550535+00:00
-- url     : https://prove2.me/submissions/6d12076b-3ca6-461c-ba56-cdb231177d4e

import Mathlib
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_a4.hex_68.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LLineiso
import Theorems.hex_51.hex_71.Thm_PositivityTheory_UnitarySelfGeneration_ll_mul
import Theorems.hex_e6.hex_70.Thm_PositivityTheory_UnitarySelfGeneration_ll_add
import Theorems.hex_16.hex_15.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon
import Theorems.hex_c7.hex_3c.Thm_PositivityTheory_UnitarySelfGeneration_ll_mon_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open PositivityTheory PositivityTheory.UnitarySelfGeneration
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} {s t : Ω} {F G : MRing ι} {α β : K → ℕ}
    (h : LlRep y c s F α) (h' : LlRep y c t G β) :
    LlRep y c (s + t) (F * llMon c β + llMon c α * G) (α + β) := by
  refine ⟨ll_add (ll_mul h.1 (ll_mon c β)) (ll_mul (ll_mon c α) h'.1), ?_⟩
  rw [map_add, map_mul, map_mul, ll_mon_add, map_mul, h.2, h'.2]
  ring
end PositivityTheory.UnitarySelfGeneration
