-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DCFlip.sign_smul_sign_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:13:57.423871+00:00
-- url     : https://prove2.me/submissions/65652f77-6ce2-4c44-a7fc-e3d2ebd03ec5

import Mathlib
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_fd.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexFlipIsomorphism

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DCFlip
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.DCFlip
theorem _root_.solution {M : Type w} [AddCommGroup M] (k : ℕ) (z : M) :
    (-1 : ℤ) ^ k • (-1 : ℤ) ^ k • z = z := by
  rw [smul_smul, ← mul_pow]; simp
end GlobalTheory.CompanionTheory.DCFlip
