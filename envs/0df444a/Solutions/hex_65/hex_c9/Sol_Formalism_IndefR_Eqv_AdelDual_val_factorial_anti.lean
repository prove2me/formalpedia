-- Prove2me | solution 1 for Formalism.IndefR.Eqv.AdelDual.val_factorial_anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:58:27.788027+00:00
-- url     : https://prove2.me/submissions/b956953a-e46a-461a-8828-1e82f7d51b7d

import Mathlib
import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_89.hex_6c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EqZeroOfMemFactorial
import Theorems.hex_75.hex_cb.Thm_Formalism_IndefR_Eqv_AdelDual_val_natCast_le_one
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.AdelDual
open Filter Topology
open IsDedekindDomain NumberField
variable {F : Type} [Field F] [NumberField F]
namespace Formalism.IndefR.Eqv.AdelDual
theorem _root_.solution (v : HeightOneSpectrum (𝓞 F)) {m m' : ℕ} (h : m ≤ m') :
    Valued.v ((m'.factorial : ℕ) : v.adicCompletion F) ≤ Valued.v ((m.factorial : ℕ) : v.adicCompletion F) := by
  induction m', h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    calc Valued.v ((k + 1 : ℕ) : v.adicCompletion F) * Valued.v ((k.factorial : ℕ) : v.adicCompletion F)
        ≤ 1 * Valued.v ((k.factorial : ℕ) : v.adicCompletion F) :=
          mul_le_mul' (val_natCast_le_one v (k + 1)) le_rfl
      _ = _ := one_mul _
      _ ≤ _ := ih
end Formalism.IndefR.Eqv.AdelDual
