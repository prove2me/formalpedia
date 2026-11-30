-- Prove2me | solution 1 for NUS.Bernoulli.piOptionEquivProd_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T22:49:40.709449+00:00
-- url     : https://prove2.me/submissions/17824e93-df09-41aa-a93e-e09262ec9956

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut

set_option autoImplicit false
open NUS
universe u
open NUS.Bernoulli
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
namespace NUS.Bernoulli
theorem _root_.solution {i : Type*} (b : Bool) (a : i → Bool) :
    (Equiv.piOptionEquivProd (β := fun _ : Option i => Bool)).symm (b, a) =
      optionOutcome b a := by
  funext t
  cases t <;> rfl
end NUS.Bernoulli
