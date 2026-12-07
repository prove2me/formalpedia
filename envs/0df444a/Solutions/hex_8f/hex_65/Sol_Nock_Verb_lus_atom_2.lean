-- Prove2me | solution 2 for Nock.Verb.lus_atom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:19:20.589484+00:00
-- url     : https://prove2.me/submissions/07e58e21-5c32-458e-afb1-ca65576d7534

module
public import Definitions.hex_69.hex_bb.Def_LeanPool_PureNock_Verb
public import Definitions.hex_23.hex_be.Def_LeanPool_PureNock_Semantics
public import Definitions.hex_fe.hex_1a.Def_LeanPool_PureNock_Agreement
set_option autoImplicit true
@[expose] public section
public section
open Nock
open Nock.Verb
open Noun
theorem solution {k : Nat} : Noun.lus (.atom k) = some (.atom (k+1)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
