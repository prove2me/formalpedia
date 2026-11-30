-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.hard_runConsistent_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:14.614488+00:00
-- url     : https://prove2.me/submissions/9e65f6b2-eaeb-4b03-9555-9a226dcba7c7

import Definitions.hex_bd.hex_c4.Def_V7_Proofs_Stage6StrictDeterministic_HardInstance
import Definitions.hex_28.hex_ce.Def_V7_Proofs_Stage6StrictDeterministic_Indistinguishability
import Theorems.hex_b5.hex_da.Thm_V7_Stage6StrictDeterministic_hard_affine_observation_eq

set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution {method : StrictLocalMethod} {eps H : ℝ}
    {trace : StrictTranscript}
    (haffine : StrictRunConsistent method (strictAffineOracle eps method.x0) trace)
    (hleft : ∀ obs ∈ trace, obs.point 0 - method.x0 0 < H) :
    StrictRunConsistent method (hardOracle eps method.x0 H) trace := by
  constructor
  · intro obs hobs
    calc
      obs = (strictAffineOracle eps method.x0).observe obs.point := haffine.1 obs hobs
      _ = (hardOracle eps method.x0 H).observe obs.point :=
        (hard_affine_observation_eq method.x0 obs.point (hleft obs hobs)).symm
  · exact haffine.2
end V7.Stage6StrictDeterministic
