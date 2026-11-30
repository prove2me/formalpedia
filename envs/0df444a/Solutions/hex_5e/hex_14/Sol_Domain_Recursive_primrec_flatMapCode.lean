-- Prove2me | solution 1 for Domain.Recursive.primrec_flatMapCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:40:30.173733+00:00
-- url     : https://prove2.me/submissions/f21cb8f5-127c-4d29-a2dd-7ae89566c5da

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Theorems.hex_0f.hex_11.Thm_Domain_Recursive_primrec_flatMapStep
import Theorems.hex_ed.hex_53.Thm_Domain_Recursive_primrec_foldCode


set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    Nat.Primrec (fun t => flatMapCode f t.unpair.1 t.unpair.2) :=
  (primrec_foldCode (primrec_flatMapStep hf) Nat.Primrec.left (Nat.Primrec.const 0)
    Nat.Primrec.right).of_eq fun _ => rfl
end Domain.Recursive
