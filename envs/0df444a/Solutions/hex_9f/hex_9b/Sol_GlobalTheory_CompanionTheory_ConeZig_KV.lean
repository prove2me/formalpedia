-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.KV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:56:35.526178+00:00
-- url     : https://prove2.me/submissions/741273f5-8953-4520-a1e9-1192b7e7b0fe

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
import Definitions.hex_4d.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Mk2EqZeroIffMemS
import Definitions.hex_bb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCoverVanishingInduction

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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
namespace GlobalTheory.CompanionTheory.ConeZig
theorem _root_.solution (A : C ⥤ CommAlgCat.{0} R) (n : ℕ) (W : Fin (n + 2) → ObjectProperty C) (p q : ℕ) (h : n + 1 < p) :
    Subsingleton ((KK A W).X p q) := by
  have e : IsEmpty (Idx (p + 1) (n + 2)) := ⟨fun i => by
    have := Fintype.card_le_of_injective _ i.2.injective
    simp only [Fintype.card_fin] at this
    omega⟩
  exact ⟨fun x y => funext fun i => (e.false i).elim⟩
end GlobalTheory.CompanionTheory.ConeZig
