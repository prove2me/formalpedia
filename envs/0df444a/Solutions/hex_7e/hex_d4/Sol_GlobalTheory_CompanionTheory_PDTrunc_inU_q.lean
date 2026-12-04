-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDTrunc.inU_q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:04:52.343954+00:00
-- url     : https://prove2.me/submissions/a2599809-20c2-4955-ae68-d6adc0889b5e

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
namespace GlobalTheory.CompanionTheory.PDTrunc
theorem _root_.solution {V : X.Opens} {T : Thick (nlFun γ 0 X q κ)} (h : InU V T) {s : ℕ} (hs : 1 ≤ s) : InU V (qT T hs) := by
  intro x _
  have e : pt (qT T hs) = Spec.map (CommRingCat.ofHom (redMap T s)) ≫ pt T := rfl
  change (pt (qT T hs)) x ∈ V
  rw [e]
  exact h (show (Spec.map (CommRingCat.ofHom (redMap T s))) x ∈ (⊤ : (Spec _).Opens) from trivial)
end GlobalTheory.CompanionTheory.PDTrunc
