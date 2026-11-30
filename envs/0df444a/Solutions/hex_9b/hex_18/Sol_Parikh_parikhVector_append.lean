-- Prove2me | solution 1 for Parikh.parikhVector_append
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T09:57:00.666797+00:00
-- url     : https://prove2.me/submissions/2f0aacea-c0e8-441f-a910-27c29c58ddb4

module
public import Definitions.hex_7d.hex_12.Def_LeanPool_Parikh_ExecutableCompiler
public import Mathlib.Computability.DFA
public import Definitions.hex_e5.hex_80.Def_LeanPool_Parikh_RegularRealization
public import Definitions.hex_f5.hex_db.Def_LeanPool_Parikh_Statements
public import Definitions.hex_e7.hex_de.Def_LeanPool_Parikh_Api
public import Theorems.hex_1c.hex_6c.Thm_Parikh_counts_append


set_option autoImplicit true
@[expose] public section
public section
open Parikh
namespace Parikh
theorem _root_.solution {T : Type*} [DecidableEq T] (u v : List T) :
    parikhVector (u ++ v) = parikhVector u + parikhVector v := counts_append u v
end Parikh
