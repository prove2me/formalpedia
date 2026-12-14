-- Prove2me | solution 1 for Renneson.Research.Modulus.Path.rectangle
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:22:46.328842+00:00
-- url     : https://prove2.me/submissions/d0bf6c9d-b578-4f87-baae-36b48bd661d7

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

section -- FormalReduction.PriceCheck
namespace Research.Modulus.Path

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rectangle : ∀ i : Fin 39, ∀ j : Fin 20,
    safety ((i.val : ℤ)+12,(j.val : ℤ)-12) := by decide +kernel

end Research.Modulus.Path
end

end Renneson

theorem solution : type_of% @Renneson.Research.Modulus.Path.rectangle := @Renneson.Research.Modulus.Path.rectangle
