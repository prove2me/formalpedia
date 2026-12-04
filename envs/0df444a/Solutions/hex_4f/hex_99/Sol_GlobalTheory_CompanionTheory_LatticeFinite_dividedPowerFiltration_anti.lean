-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatticeFinite.dividedPowerFiltration_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:45:31.825976+00:00
-- url     : https://prove2.me/submissions/42afdec0-930d-4750-a58e-b7180c40ec96

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_14.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClassStatement
import Definitions.hex_d6.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScalarMultiplicationShiftsFiltrationStatement
import Definitions.hex_dc.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedSplittingOverLatticeBaseStatement
import Definitions.hex_f3.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFgPullSqC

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatticeFinite
universe u v u' v'
namespace GlobalTheory.CompanionTheory.LatticeFinite
theorem _root_.solution {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {r r' : ℕ} (h : r ≤ r') :
    pdP δ r' ≤ pdP δ r :=
  Ideal.span_mono fun _ ⟨l, h₁, h₂, h₃⟩ => ⟨l, h₁, h.trans h₂, h₃⟩
end GlobalTheory.CompanionTheory.LatticeFinite
