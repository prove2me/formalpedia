-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc.chain_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:15:48.913735+00:00
-- url     : https://prove2.me/submissions/7544a5b1-e3e0-4967-8be8-3bb61faad467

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
theorem _root_.solution {n : ℕ} {c c' : Fin (n + 1) ⥤ Pᵒᵖ} (h : ∀ i, c.obj i = c'.obj i) : c = c' :=
  CategoryTheory.Functor.ext h (fun _ _ _ => Quiver.Hom.unop_inj (Subsingleton.elim _ _))
end GlobalTheory.CompanionTheory.Hodge.Nerve.Acyc
