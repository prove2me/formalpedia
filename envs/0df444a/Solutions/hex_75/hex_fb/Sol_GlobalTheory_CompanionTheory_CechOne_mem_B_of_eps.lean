-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechOne.mem_B_of_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:51:11.981121+00:00
-- url     : https://prove2.me/submissions/d641d3fc-373a-4bfb-a401-f09f17dbed29

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_fe.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechDApply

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
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
universe w w'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechOne
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R} {E : Cx.{w'} R} (e : DCx.AugRow E K) {a : ℕ}
namespace GlobalTheory.CompanionTheory.CechOne
theorem _root_.solution (hinj : ∀ q, Function.Injective (e.ε q)) (h : ∀ q, q ≤ a → LowB e q) {q : ℕ} (hq : q ≤ a)
    (z : E.X q) (hz : e.ε q z ∈ (K.col 0).B q) : z ∈ E.B q := by
  obtain ⟨z', hz', h'⟩ := (h q hq).2 _ hz (e.hε q z)
  rwa [← hinj q h']
end GlobalTheory.CompanionTheory.CechOne
