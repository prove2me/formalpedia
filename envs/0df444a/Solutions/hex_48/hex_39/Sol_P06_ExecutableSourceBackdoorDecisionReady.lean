-- Prove2me | solution 1 for P06_ExecutableSourceBackdoorDecisionReady
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T12:42:04.741936+00:00
-- url     : https://prove2.me/submissions/2b2bc085-24f2-431f-8623-49cfcd9fb003

import Definitions.hex_e9.hex_10.Def_P06_ExecutableSourceBackdoorModelReady

theorem solution
    {N n : Nat}
    (C : Fin n → Finset (SourcePreserving.Literal (Fin N)))
    (k : Nat)
    (hwidth : ∀ i, (C i).card ≤ 3) :
    ((SourcePreserving.FinIndexProgram.run C k).isSome ↔
      ∃ B : Finset (Fin N), B.card ≤ k ∧
        SourcePreserving.strongDoubleOccurrence B C) ∧
    (SourcePreserving.FinIndexProgram.enumerateEdges C).length ≤ N * n * n * n ∧
    (∀ E ∈ SourcePreserving.FinIndexProgram.enumerateEdges C, E.length ≤ 4) ∧
    SourcePreserving.FinIndexProgram.worstCalls k
      (SourcePreserving.FinIndexProgram.enumerateEdges C) ≤
      RankFourSearch.nodeBound k ∧
    (P06_ExecutableSourceBackdoorModelReady C).card ≤
      Fintype.card (Fin N) * n * n * n := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact SourcePreserving.FinIndexProgram.run_strongDoubleOccurrence_iff C k
  · exact SourcePreserving.FinIndexProgram.run_enumeration_length_bound C
  · exact SourcePreserving.FinIndexProgram.enumerateEdges_rank_four C hwidth
  · exact SourcePreserving.FinIndexProgram.worstCalls_enumerate_le_nodeBound C k hwidth
  · simpa [P06_ExecutableSourceBackdoorModelReady] using
      SourcePreserving.sourceEdgeFamily_card_le_poly C

#print axioms solution
