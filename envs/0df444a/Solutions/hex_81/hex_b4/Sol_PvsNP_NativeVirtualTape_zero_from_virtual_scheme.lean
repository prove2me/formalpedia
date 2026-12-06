-- Prove2me | solution 1 for PvsNP.NativeVirtualTape.zero_from_virtual_scheme
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T06:24:35.741494+00:00
-- url     : https://prove2.me/submissions/2cb12941-32cf-4933-9a80-37400db85250

import Definitions.hex_ee.hex_7b.Def_PvsNP_NativeVirtualTape
import Theorems.hex_4d.hex_82.Thm_PvsNP_NativeRelationalSummary_zero_from_ranked_relational_plan

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.WorkTapeAlphabet PvsNP.NativeVirtualTape
open PvsNP.NativeCellSummary (project)
open PvsNP.NativeRelationalSummary (Valid)

theorem solution (d : Desc) (x : List ℕ) (T : ℕ) (As : Alphabets)
    (alphabetCount : As.length = d.tapes) (blanks : ∀ A ∈ As, none ∈ A)
    (allowed : ∀ row ∈ d.table, writesWithin As row.2.workTapes = true)
    {State Query Virtual : Type*} {realArity virtualArity guardArity updateArity : ℕ}
    (scheme : Scheme d State Query Virtual realArity virtualArity guardArity updateArity)
    (valid : Valid x As scheme.lift)
    (initial : scheme.invariant (project d (init d)) scheme.initialState)
    (startRelations : ∀ q, (scheme.relation scheme.initialState q).valid (fun _ => none)
      (fun j => scheme.initialValue ((scheme.relation scheme.initialState q).virtualAddresses j)))
    (budget : scheme.rank (project d (init d)) scheme.initialState ≤ T) :
    0 ∈ (simulate d x T).1 :=
  PvsNP.NativeRelationalSummary.zero_from_ranked_relational_plan d x T As alphabetCount blanks
    allowed scheme.lift valid initial startRelations budget

#print axioms solution
