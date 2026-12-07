-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MPDict.HermRep.exists_isHermRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:24:50.957092+00:00
-- url     : https://prove2.me/submissions/fbfeef3a-f450-492e-86de-122ebbf88f92

import Mathlib
import Definitions.hex_3d.hex_55.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ArakelovCycleHeights_QpSndStr
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_ef.hex_66.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ArFormExists_466313de419d7e41
import Definitions.hex_40.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullHermPullLine
import Definitions.hex_a5.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIsUnder
import Definitions.hex_97.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullRatioTopEq
import Definitions.hex_63.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProdZpowSingle
import Definitions.hex_ff.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvProdBlockUnit
import Theorems.hex_fa.hex_59.Thm_GlobalTheory_CompanionTheory_MPDict_HermRep_isHermRep_lineOf
import Theorems.hex_c3.hex_37.Thm_GlobalTheory_CompanionTheory_MPDict_TwUnits_exists_units
import Theorems.hex_c5.hex_81.Thm_GlobalTheory_CompanionTheory_MPDict_UnderExists_exists_isUnder
import Theorems.hex_01.hex_49.Thm_GlobalTheory_CompanionTheory_MPDict_isUnder_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.ProjSpace GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt
open GroundTheory.Arith.SchemeCoh GroundTheory.Arith.SchemeCoh.ProjSpace
open GlobalTheory.ArithmeticHeightTower GlobalTheory.CompanionTheory.MPDict ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MPDict GlobalTheory.CompanionTheory.MPDict.HermRep
namespace GlobalTheory.CompanionTheory.MPDict.HermRep
theorem _root_.solution : ∀ (m : ℕ) (n : Fin (m + 1) → ℕ) (M : HermLB (mpStr ℤ m n)), IsTwB M →
    ∃ A : Geo.HermLine (Bk n), IsHermRep M A := by
  intro m n M hM
  obtain ⟨c, t, ⟨hw⟩⟩ := hM
  obtain ⟨u, h1, h2⟩ := GlobalTheory.CompanionTheory.MPDict.TwUnits.exists_units m n M.B c t M.isLB hw
  exact ⟨_, isHermRep_lineOf M _ u h1 h2 (GlobalTheory.CompanionTheory.MPDict.UnderExists.exists_isUnder m n) (GlobalTheory.CompanionTheory.MPDict.isUnder_unique m n)⟩
end GlobalTheory.CompanionTheory.MPDict.HermRep
