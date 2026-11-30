-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.DerComap.secEmb_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:45:48.713187+00:00
-- url     : https://prove2.me/submissions/31f8f61d-383c-423d-a122-77d758371efa

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.BZNuPair.DerComap
theorem _root_.solution (u : GL (Fin (d 1)) k) (a : Fin (d 0)) (b : Fin (d 1)) :
    (secEmb d h u : Matrix (Fin N) (Fin N) k) (stdBlocks d h ⟨0, a⟩) (stdBlocks d h ⟨1, b⟩) = 0 :=
  leviEmb_apply_ne (m := fun a => Fin (d a)) k (stdBlocks d h) (secondEmb d u) (a := 0) (b := 1) (by decide) a b
end GlobalTheory.CompanionTheory.BZNuPair.DerComap
