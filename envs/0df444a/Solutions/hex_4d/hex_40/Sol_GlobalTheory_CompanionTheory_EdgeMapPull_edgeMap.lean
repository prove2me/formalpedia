-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EdgeMapPull.edgeMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:53:59.551712+00:00
-- url     : https://prove2.me/submissions/b8309f50-3f2e-4023-9aca-f3c0d48dd989

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_25.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullCZsmul
import Theorems.hex_34.hex_aa.Thm_GlobalTheory_CompanionTheory_EdgeMapPull_d_pullC
import Theorems.hex_31.hex_87.Thm_GlobalTheory_CompanionTheory_EdgeMapPull_st_pullC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory.CompanionTheory.EdgeMapPull
namespace GlobalTheory.CompanionTheory.EdgeMapPull
theorem _root_.solution : CrystallineSemistableComparison.E.EdgeMap := by
  intro R R' _ _ σ C C' _ _ F F' T T' m n j x h hE
  obtain ⟨z, hz, hS, rfl⟩ := hE
  exact ⟨m.pullC j z, by rw [m.d_pullC, hz, map_zero], st_pullC n z j 0 x hS, rfl⟩
end GlobalTheory.CompanionTheory.EdgeMapPull
