-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.coe_projP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:53:20.597756+00:00
-- url     : https://prove2.me/submissions/7167a5f8-c859-4844-a36a-3efbdfe16d4f

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Flag
theorem _root_.solution (H : IsHerm c h) {x y : V} (hy : IsHyp h x y) (z : V) :
    (projP H hy z : V) = projV H x y z := rfl
end GlobalTheory.CompanionTheory.KFin.Flag
