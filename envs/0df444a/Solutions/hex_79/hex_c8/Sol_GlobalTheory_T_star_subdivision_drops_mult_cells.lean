-- Prove2me | solution 1 for GlobalTheory.T.star_subdivision_drops_mult_cells
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T21:49:13.177359+00:00
-- url     : https://prove2.me/submissions/f391052d-4bf4-492d-9075-bf9a2465378b

import Mathlib
import Definitions.hex_0d.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionRemovesMaxMultiplicityCells
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_59.hex_f5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarSubdivisionDropsMultCells
import Definitions.hex_31.hex_3c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarSubdivisionDropsMultCellsStatement
import Theorems.hex_12.hex_fe.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarSubdivisionDropsCells_exists_star_drop_multCells
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_PolFan_exists_star_drop_multCells
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O) (w0 : O), CMOrd O bar → ∀ (q : ℕ) (φ lab : InvFun O),
    (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Dominates bar X) →
    IsPolyFan bar q φ → IsTwG w0 φ → IsTwG w0 lab → SimpLab bar q φ lab → ∀ M n : ℕ, 2 ≤ M →
    maxMult bar q φ ≤ M → MultCellsAmong bar q φ M (n + 1) →
    ∃ φ' lab' : InvFun O, IsPolyFan bar q φ' ∧ IsTwG w0 φ' ∧ IsTwG w0 lab' ∧ SimpLab bar q φ' lab' ∧
      Subordinate bar q φ' φ ∧ maxMult bar q φ' ≤ M ∧ MultCellsAmong bar q φ' M n := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivisionDropsCells.exists_star_drop_multCells | exact GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivisionDropsCells.exists_star_drop_multCells | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.StarSubdivisionDropsCells.exists_star_drop_multCells <;> assumption)
end _root_.GlobalTheory.T
