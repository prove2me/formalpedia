-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeCech.sgl_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:12.597136+00:00
-- url     : https://prove2.me/submissions/fab059d3-8249-465c-bb6f-f07027fd64a5

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeCech
universe w
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R} (F : DFil K)
namespace GlobalTheory.CompanionTheory.ConeCech
theorem _root_.solution {r : ℤ} {p q : ℕ} {x : K.X p q} (hx : x ∈ F.L r p q) (a b : ℕ) : K.sgl p q x a b ∈ F.L r a b := by
  by_cases h : a = p ∧ b = q
  · obtain ⟨rfl, rfl⟩ := h
    rwa [K.sgl_self]
  · rw [K.sgl_ne x (by omega)]
    exact zero_mem _
end GlobalTheory.CompanionTheory.ConeCech
