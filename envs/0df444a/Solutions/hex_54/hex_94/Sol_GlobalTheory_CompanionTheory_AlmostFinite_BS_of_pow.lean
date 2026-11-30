-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.BS.of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:44:35.42673+00:00
-- url     : https://prove2.me/submissions/6c106487-1eb7-423d-af9e-53988e77554e

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_a5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsion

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
universe w
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.AlmostFinite
namespace BS
theorem _root_.solution {c : R} {M : Type w} [AddCommGroup M] [Module R M] (k : ℕ)
    (h : ∀ x : M, c ^ k • x = 0) : BS c M :=
  ⟨k, fun x _ _ => h x, fun x _ => h x⟩
end BS
end GlobalTheory.CompanionTheory.AlmostFinite
