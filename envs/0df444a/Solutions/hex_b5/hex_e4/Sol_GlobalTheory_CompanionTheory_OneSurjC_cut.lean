-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:44:24.426999+00:00
-- url     : https://prove2.me/submissions/1e142c46-8764-40a4-89fb-6daaceb0ca0d

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {n a p : ℕ} (hn : p + a = n) {z : ∀ p q, K.X p q} (hz : z ∈ K.T n) (hs : Vn K (a + 1) z) :
    Vn K a (z - K.sgl p a (z p a)) := fun p' q h => by
  rw [Pi.sub_apply, Pi.sub_apply]
  by_cases h1 : p' = p ∧ q = a
  · obtain ⟨rfl, rfl⟩ := h1
    rw [K.sgl_self, sub_self]
  · rw [K.sgl_ne _ (by omega), sub_zero]
    by_cases h2 : q = a
    · subst h2
      exact hz _ _ (by omega)
    · exact hs _ _ (by omega)
end GlobalTheory.CompanionTheory.OneSurjC
