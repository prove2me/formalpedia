-- Prove2me | solution 2 for GroundTheory.Global.Cyclotomic.val_unitsPadicEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:31:34.062371+00:00
-- url     : https://prove2.me/submissions/7a73c6e3-8798-4e41-b247-46bdbfa3273b

import Mathlib
import Definitions.hex_41.hex_cb.Def_GroundTheory_GlobalFields_CyclotomicCharacters_Character
import Definitions.hex_44.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContinuousToZModPow
import Definitions.hex_75.hex_5d.Def_GroundTheory_GlobalFields_CyclotomicCharacters_ProfinitePadic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open scoped GroundTheory.LocalField.Abstract
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Cyclotomic
open GroundTheory.LocalField.Abstract
theorem solution (u : ℤ̂ˣ) (q : Nat.Primes) :
    (unitsPadicEquiv u q : ℤ_[q]) = toPadicInt q u := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold toPadicInt; first | rfl | simp_all | ring | omega | grind | aesop)
