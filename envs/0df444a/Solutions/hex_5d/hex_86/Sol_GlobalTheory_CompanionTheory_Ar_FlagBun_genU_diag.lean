-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.genU_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:39.625114+00:00
-- url     : https://prove2.me/submissions/94a0f1d4-a46b-44d7-ad15-2e6ec3e9fc98

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_61.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagOverGenericField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {S : Type} {r : S → ℕ}
namespace GlobalTheory.CompanionTheory.Ar.FlagBun
theorem _root_.solution (s : S) (k : Fin (r s)) : genU Ω r s k k = 1 := by
  simp [genU]
end GlobalTheory.CompanionTheory.Ar.FlagBun
