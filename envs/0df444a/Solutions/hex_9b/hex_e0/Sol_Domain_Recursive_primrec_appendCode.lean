-- Prove2me | solution 1 for Domain.Recursive.primrec_appendCode
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:38:38.802135+00:00
-- url     : https://prove2.me/submissions/158e8dd9-a649-49e9-a8f9-af05f59aba04

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Theorems.hex_21.hex_a0.Thm_Domain_Recursive_primrec_consStep2
import Theorems.hex_ed.hex_53.Thm_Domain_Recursive_primrec_foldCode


set_option autoImplicit true
open Domain Domain.Recursive
namespace Domain.Recursive
theorem _root_.solution : Nat.Primrec (fun t => appendCode t.unpair.1 t.unpair.2) :=
  (primrec_foldCode primrec_consStep2 (Nat.Primrec.const 0) Nat.Primrec.right
    Nat.Primrec.left).of_eq fun _ => rfl
end Domain.Recursive
