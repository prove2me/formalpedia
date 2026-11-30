-- Prove2me | solution 1 for PI.GZeroLogBound.UnitaryGroupMassFormula.card_GL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:37:16.467286+00:00
-- url     : https://prove2.me/submissions/93b7c1b2-be6e-44de-9f38-761d5ed42b56

import Mathlib
import Definitions.hex_ef.hex_c8.Def_Formalism_PeriodIntegrals_GZeroLogBound
import Definitions.hex_4e.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GeneralLinearCardBound_ZeroLogBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GZeroLogBound PI.GZeroLogBound.UnitaryGroupMassFormula
open Formalism.BasicNotions
namespace PI.GZeroLogBound.UnitaryGroupMassFormula
theorem _root_.solution (r g : ℕ) [NeZero g] :
    Nat.card (GL (Fin r) (ZMod g)) ≤ g ^ (r * r) := by
  have h1 : Nat.card (GL (Fin r) (ZMod g)) ≤ Nat.card (Matrix (Fin r) (Fin r) (ZMod g)) :=
    Nat.card_le_card_of_injective _ Units.val_injective
  have h2 : Nat.card (Matrix (Fin r) (Fin r) (ZMod g)) = g ^ (r * r) := by
    show Nat.card (Fin r → Fin r → ZMod g) = _
    rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card (α := Fin r), Fintype.card_fin, ← pow_mul]
  omega
end PI.GZeroLogBound.UnitaryGroupMassFormula
