-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc.NC_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:52:49.161344+00:00
-- url     : https://prove2.me/submissions/e66480c9-788c-401e-ae03-6237b315a980

import Mathlib
import Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
import Definitions.hex_47.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinducedNerveAcyclic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.CompanionTheory.Hodge.Nerve
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hodge GlobalTheory.CompanionTheory.Hodge.Nerve GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc
variable {R : Type} [CommRing R] {P : Type} [SemilatticeInf P]
namespace GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc
theorem _root_.solution (M : P → ModuleCat.{0} R) {n : ℕ} {f g : NC (coind M) n}
    (h : ∀ c b hb, valL M c b hb f = valL M c b hb g) : f = g := by
  funext c b
  exact h c b.1 b.2
end GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc
