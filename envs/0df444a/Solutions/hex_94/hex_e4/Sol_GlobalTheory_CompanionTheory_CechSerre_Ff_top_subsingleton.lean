-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechSerre.Ff_top_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T13:40:55.946317+00:00
-- url     : https://prove2.me/submissions/ef577707-297e-4b11-a3cc-9a53ba8a2012

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_30.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
universe w v u
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechSerre
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.CechSerre
theorem _root_.solution (K : DCx.{w} R) (n : ℕ) : Subsingleton (Ff K n (n + 1)) := by
  have h0 : ∀ z : Zf K n (n + 1), z = 0 := by
    intro z
    refine Subtype.ext (Subtype.ext (Subtype.ext (funext fun p => funext fun q => ?_)))
    by_cases hp : p < n + 1
    · exact z.2 p q hp
    · exact z.1.1.2 p q (by omega)
  refine ⟨fun x y => ?_⟩
  obtain ⟨x, a, rfl⟩ := x
  obtain ⟨y, b, rfl⟩ := y
  rw [h0 a, h0 b]
end GlobalTheory.CompanionTheory.CechSerre
