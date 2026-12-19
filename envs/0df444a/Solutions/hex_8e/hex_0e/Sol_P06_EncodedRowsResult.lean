-- Prove2me | solution 1 for P06_EncodedRowsResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:48:22.110088+00:00
-- url     : https://prove2.me/submissions/7a51497d-7a86-48aa-a8dd-4b3b4ad3332d

import Definitions.hex_8e.hex_a5.Def_P06_EncodedRowsModel

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

end QueryDAG.ExplicitReductionDAG

open QueryDAG.FiniteGridChecker
open QueryDAG.ExplicitReductionDAG

theorem solution (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    (∀ c : Code cnf w x, c ∈ enumerateCodes cnf w x) ∧
    (enumerateCodes cnf w x).length =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    Nonempty (Graph cnf w x ≃ Code cnf w x) ∧
    (encodedRows cnf w x hw hx).length =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    (∀ n : Graph cnf w x, ∃ row ∈ encodedRows cnf w x hw hx,
      row.source = encode cnf w x n ∧ row.label = query cnf w x n ∧
      row.whenFalse = encode cnf w x (compressedNext cnf w x hw hx n false) ∧
      row.whenTrue = encode cnf w x (compressedNext cnf w x hw hx n true)) ∧
    (∀ row ∈ encodedRows cnf w x hw hx, ∀ v,
      row.label = some v →
      acyclicRank cnf w x hw hx (decode cnf w x row.whenFalse) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source) ∧
      acyclicRank cnf w x hw hx (decode cnf w x row.whenTrue) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source)) ∧
    (∀ {dest : Graph cnf w x} {trace : List (Nat × Bool)},
      EncodedRun cnf w x hw hx (.selectW ⟨0, hw⟩) trace dest →
      trace.length ≤ (cnf.length + 1) * (maxWidth cnf + 1) + 9 + 4 * x + w) := by
  exact ⟨mem_enumerateCodes cnf w x,
    enumerateCodes_length cnf w x,
    ⟨nodeCodeEquiv cnf w x⟩,
    encodedRows_length cnf w x hw hx,
    encodedRows_complete cnf w x hw hx,
    encodedRows_edges_acyclic cnf w x hw hx,
    fun hrun => root_compressedRun_length_bound cnf w x hw hx hrun⟩

#print axioms solution
