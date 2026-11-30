-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfN.flat_Cn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:00:39.739141+00:00
-- url     : https://prove2.me/submissions/3dd8f2f7-9c9a-4f9b-bad3-6baddf7f55b6

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_03.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyProjectorComplexBoundedStatement
import Definitions.hex_d7.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChainHomotopyFiniteProjectorStatement
import Definitions.hex_e6.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteChains
import Theorems.hex_95.hex_bb.Thm_GlobalTheory_CompanionTheory_PerfN_finite_chains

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
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfN
namespace GlobalTheory.CompanionTheory.PerfN
theorem _root_.solution {R : Type} [CommRing R] (P : Type) [PartialOrder P] [Finite P] (F : Pᵒᵖ ⥤ CommAlgCat.{0} R)
    (hF : ∀ T, Module.Flat R (F.obj T)) (n : ℕ) : Module.Flat R (Cn F n) := by
  have := finite_chains P n
  have := Fintype.ofFinite (Fin (n + 1) ⥤ Pᵒᵖ)
  classical
  exact Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype R (Fin (n + 1) ⥤ Pᵒᵖ)
    (fun c ↦ F.obj (c.obj (Fin.last n)))).symm
end GlobalTheory.CompanionTheory.PerfN
