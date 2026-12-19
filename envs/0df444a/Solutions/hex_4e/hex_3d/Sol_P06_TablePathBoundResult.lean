-- Prove2me | solution 1 for P06_TablePathBoundResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T14:07:39.629346+00:00
-- url     : https://prove2.me/submissions/77f60198-a483-459a-ae3e-c8c7011ef934

import Definitions.hex_df.hex_c8.Def_P06_TablePathBoundModel

set_option autoImplicit false

namespace P06TablePathBoundProof
open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG

theorem decode_encode (cnf : CNF) (w x : Nat) (n : Graph cnf w x) :
    decode cnf w x (encode cnf w x n) = n := by
  cases n <;> simp [encode, decode, terminalCode]

theorem terminalTarget_rank_le (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) :
    acyclicRank cnf w x hw hx (terminalTarget cnf w x n) ≤
      acyclicRank cnf w x hw hx n := by
  cases n <;> simp [terminalTarget, acyclicRank, gridBand, mainBase, pairBase, wBase]
    <;> (try split_ifs) <;> (try simp [acyclicRank]) <;> omega

theorem normalize_rank_le (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) :
    acyclicRank cnf w x hw hx (normalizeNode cnf w x n) ≤ acyclicRank cnf w x hw hx n := by
  unfold normalizeNode
  split_ifs
  · exact terminalTarget_rank_le cnf w x hw hx n
  · exact Nat.le_refl _

theorem compressedNext_rank_lt (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) (v : Nat) (b : Bool)
    (hq : query cnf w x n = some v) :
    acyclicRank cnf w x hw hx (compressedNext cnf w x hw hx n b) <
      acyclicRank cnf w x hw hx n := by
  unfold compressedNext
  have hnext := query_next_rank_lt cnf w x hw hx n v b hq
  exact lt_of_le_of_lt
    (normalize_rank_le cnf w x hw hx (next cnf w x hw hx n b)) hnext

theorem mem_enumerateCodes (cnf : CNF) (w x : Nat) (c : Code cnf w x) :
    c ∈ enumerateCodes cnf w x := by
  rcases c with i | i | ⟨i, b⟩ | ⟨i, k⟩ | i | ⟨i, phase, bit⟩ | ⟨i, j⟩ | k <;>
    simp [enumerateCodes, terminalCode]

theorem normalizedRows_find_node (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x)
    (hn : normalizeNode cnf w x n = n) :
    ∃ row ∈ normalizedRows cnf w x hw hx,
      row.source = encode cnf w x n ∧ row.label = query cnf w x n ∧
      row.whenFalse = encode cnf w x (compressedNext cnf w x hw hx n false) ∧
      row.whenTrue = encode cnf w x (compressedNext cnf w x hw hx n true) := by
  let c := encode cnf w x n
  have hnormalized : normalizeNode cnf w x (decode cnf w x c) = decode cnf w x c := by
    simpa [c, decode_encode] using hn
  have hfilter : c ∈ normalizedCodes cnf w x := by
    exact List.mem_filter.mpr ⟨mem_enumerateCodes cnf w x c,
      of_decide_eq_true (by simpa using hnormalized)⟩
  refine ⟨encodedRow cnf w x hw hx c,
    List.mem_map.mpr ⟨c, hfilter, rfl⟩, ?_⟩
  simp [encodedRow, c, decode_encode]

theorem normalizedRow_shape (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (row : EncodedRow cnf w x)
    (hrow : row ∈ normalizedRows cnf w x hw hx) :
    row.label = query cnf w x (decode cnf w x row.source) ∧
    row.whenFalse = encode cnf w x
      (compressedNext cnf w x hw hx (decode cnf w x row.source) false) ∧
    row.whenTrue = encode cnf w x
      (compressedNext cnf w x hw hx (decode cnf w x row.source) true) ∧
    normalizeNode cnf w x (decode cnf w x row.source) = decode cnf w x row.source := by
  rcases List.mem_map.mp hrow with ⟨c, hc, rfl⟩
  have hnormalized :
      normalizeNode cnf w x (decode cnf w x c) = decode cnf w x c :=
    of_decide_eq_true (List.mem_filter.mp hc).2
  exact ⟨rfl, rfl, rfl, hnormalized⟩

theorem forceWTraceOne_tableRun (cnf : CNF) :
    TableRun cnf 1 1 (by decide) (by decide)
      (normalizedRows cnf 1 1 (by decide) (by decide))
      (encode cnf 1 1 (.selectW ⟨0, by decide⟩))
      [(selectorWVar 1 1 0, false), (0, false), (0, true)]
      (encode cnf 1 1 .poison) := by
  let hw : 0 < 1 := by decide
  let hx : 0 < 1 := by decide
  let root : Graph cnf 1 1 := .selectW ⟨0, hw⟩
  let first : Graph cnf 1 1 := .forceFirst ⟨0, by decide⟩
  let second : Graph cnf 1 1 := .forceSecond ⟨0, by decide⟩
  let poison : Graph cnf 1 1 := .poison
  have hroot : normalizeNode cnf 1 1 root = root := by simp [root, normalizeNode, query]
  have hfirst : normalizeNode cnf 1 1 first = first := by simp [first, normalizeNode, query]
  have hsecond : normalizeNode cnf 1 1 second = second := by simp [second, normalizeNode, query]
  have hpoison : normalizeNode cnf 1 1 poison = poison := by
    simp [poison, normalizeNode, query, terminalTarget]
  obtain ⟨r0, hr0, hs0, hl0, hf0, ht0⟩ :=
    normalizedRows_find_node cnf 1 1 hw hx root hroot
  obtain ⟨r1, hr1, hs1, hl1, hf1, ht1⟩ :=
    normalizedRows_find_node cnf 1 1 hw hx first hfirst
  obtain ⟨r2, hr2, hs2, hl2, hf2, ht2⟩ :=
    normalizedRows_find_node cnf 1 1 hw hx second hsecond
  obtain ⟨r3, hr3, hs3, hl3, hf3, ht3⟩ :=
    normalizedRows_find_node cnf 1 1 hw hx poison hpoison
  have hlabel0 : r0.label = some (selectorWVar 1 1 0) := by rw [hl0]; rfl
  have hlabel1 : r1.label = some 0 := by rw [hl1]; rfl
  have hlabel2 : r2.label = some 0 := by rw [hl2]; rfl
  have hlabel3 : r3.label = none := by rw [hl3]; rfl
  have hnext0 : r0.whenFalse = encode cnf 1 1 first := by
    simpa [root, first, compressedNext, normalizeNode, next, query] using hf0
  have hnext1 : r1.whenFalse = encode cnf 1 1 second := by
    simpa [first, second, compressedNext, normalizeNode, next, query] using hf1
  have hnext2 : r2.whenTrue = encode cnf 1 1 poison := by
    simpa [second, poison, compressedNext, normalizeNode, next, query, terminalTarget] using ht2
  have hstop : TableRun cnf 1 1 hw hx (normalizedRows cnf 1 1 hw hx)
      (encode cnf 1 1 poison) [] (encode cnf 1 1 poison) := by
    simpa [hs3] using (TableRun.stop r3 hr3 hlabel3)
  have hsecondRun : TableRun cnf 1 1 hw hx (normalizedRows cnf 1 1 hw hx)
      (encode cnf 1 1 second) [(0, true)] (encode cnf 1 1 poison) := by
    have htail : TableRun cnf 1 1 hw hx (normalizedRows cnf 1 1 hw hx)
        (if true = true then r2.whenTrue else r2.whenFalse) [] (encode cnf 1 1 poison) := by
      simpa [hnext2] using hstop
    have hs := TableRun.step r2 0 true [] (encode cnf 1 1 poison) hr2 hlabel2 htail
    simpa [hs2, hnext2] using hs
  have hfirstRun : TableRun cnf 1 1 hw hx (normalizedRows cnf 1 1 hw hx)
      (encode cnf 1 1 first) [(0, false), (0, true)] (encode cnf 1 1 poison) := by
    have htail : TableRun cnf 1 1 hw hx (normalizedRows cnf 1 1 hw hx)
        (if false = true then r1.whenTrue else r1.whenFalse)
        [(0, true)] (encode cnf 1 1 poison) := by
      simpa [hnext1] using hsecondRun
    have hs := TableRun.step r1 0 false [(0, true)] (encode cnf 1 1 poison)
      hr1 hlabel1 htail
    simpa [hs1, hnext1] using hs
  have hrootTail : TableRun cnf 1 1 hw hx (normalizedRows cnf 1 1 hw hx)
      (if false = true then r0.whenTrue else r0.whenFalse)
      [(0, false), (0, true)] (encode cnf 1 1 poison) := by
    simpa [hnext0] using hfirstRun
  have hrootRun := TableRun.step r0 (selectorWVar 1 1 0) false
      [(0, false), (0, true)] (encode cnf 1 1 poison) hr0 hlabel0 hrootTail
  simpa [root, poison, hs0, hnext0] using hrootRun

theorem tableRun_length_le_rank (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (table : List (EncodedRow cnf w x))
    {source dest : Code cnf w x} {tracePrefix : List (Nat × Bool)}
    (hrun : TableRun cnf w x hw hx table source tracePrefix dest)
    (hrows : ∀ row, row ∈ table → row ∈ normalizedRows cnf w x hw hx) :
    tracePrefix.length ≤ acyclicRank cnf w x hw hx (decode cnf w x source) := by
  induction hrun with
  | stop row hrow hlabel => simp
  | @step row v b rest dest hrow hlabel htail ih =>
      have hshape := normalizedRow_shape cnf w x hw hx row (hrows row hrow)
      have hquery : query cnf w x (decode cnf w x row.source) = some v := by
        rw [← hshape.1]
        exact hlabel
      have hdecrease :
          acyclicRank cnf w x hw hx
              (decode cnf w x (if b then row.whenTrue else row.whenFalse)) <
            acyclicRank cnf w x hw hx (decode cnf w x row.source) := by
        cases b with
        | false =>
            have hnext : decode cnf w x row.whenFalse =
                compressedNext cnf w x hw hx (decode cnf w x row.source) false := by
              rw [hshape.2.1, decode_encode]
            simpa [hnext] using
              compressedNext_rank_lt cnf w x hw hx _ v false hquery
        | true =>
            have hnext : decode cnf w x row.whenTrue =
                compressedNext cnf w x hw hx (decode cnf w x row.source) true := by
              rw [hshape.2.2.1, decode_encode]
            simpa [hnext] using
              compressedNext_rank_lt cnf w x hw hx _ v true hquery
      simp only [List.length_cons]
      omega

theorem root_tableRun_length_bound (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) {tracePrefix : List (Nat × Bool)}
    {dest : Code cnf w x}
    (hrun : TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
      (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix dest) :
    tracePrefix.length ≤ (cnf.length + 1) * (maxWidth cnf + 1) + w + 4 * x + 9 := by
  have h := tableRun_length_le_rank cnf w x hw hx
    (normalizedRows cnf w x hw hx) hrun (fun _ hr => hr)
  rw [decode_encode] at h
  have hroot : acyclicRank cnf w x hw hx (.selectW ⟨0, hw⟩) =
      (cnf.length + 1) * (maxWidth cnf + 1) + w + 4 * x + 9 := by
    simp [acyclicRank, wBase, pairBase, mainBase, gridBand]
    omega
  rw [hroot] at h
  exact h

end P06TablePathBoundProof

open QueryDAG.FiniteGridChecker QueryDAG.ExplicitReductionDAG P06TablePathBound

theorem solution
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    (∀ (table : List (EncodedRow cnf w x)), CanonicalTableSubtable cnf w x hw hx table →
      ∀ (source dest : Code cnf w x) (tracePrefix : List (Nat × Bool)),
        TableRun cnf w x hw hx table source tracePrefix dest →
          tracePrefix.length ≤ acyclicRank cnf w x hw hx (decode cnf w x source)) ∧
    (∀ (tracePrefix : List (Nat × Bool)) (dest : Code cnf w x),
      TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
        (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix dest →
        tracePrefix.length ≤
          (cnf.length + 1) * (maxWidth cnf + 1) + w + 4 * x + 9) := by
  constructor
  · intro table hsub source dest tracePrefix hrun
    exact P06TablePathBoundProof.tableRun_length_le_rank cnf w x hw hx table hrun hsub
  · intro tracePrefix dest hrun
    exact P06TablePathBoundProof.root_tableRun_length_bound cnf w x hw hx hrun

#print axioms _root_.solution
#check _root_.solution

example :
    TableRun ([] : CNF) 1 1 (by decide) (by decide)
      (normalizedRows [] 1 1 (by decide) (by decide))
      (encode [] 1 1 (.selectW ⟨0, by decide⟩))
      [(selectorWVar 1 1 0, false), (0, false), (0, true)]
      (encode [] 1 1 .poison) :=
  P06TablePathBoundProof.forceWTraceOne_tableRun ([] : CNF)

example :
    TableRun ([[]] : CNF) 1 1 (by decide) (by decide)
      (normalizedRows [[]] 1 1 (by decide) (by decide))
      (encode [[]] 1 1 (.selectW ⟨0, by decide⟩))
      [(selectorWVar 1 1 0, false), (0, false), (0, true)]
      (encode [[]] 1 1 .poison) :=
  P06TablePathBoundProof.forceWTraceOne_tableRun ([[]] : CNF)

example :
    TableRun ([[(0, true)]] : CNF) 1 1 (by decide) (by decide)
      (normalizedRows [[(0, true)]] 1 1 (by decide) (by decide))
      (encode [[(0, true)]] 1 1 (.selectW ⟨0, by decide⟩))
      [(selectorWVar 1 1 0, false), (0, false), (0, true)]
      (encode [[(0, true)]] 1 1 .poison) :=
  P06TablePathBoundProof.forceWTraceOne_tableRun ([[(0, true)]] : CNF)

example : (3 : Nat) ≤ 15 := by
  have h := P06TablePathBoundProof.root_tableRun_length_bound ([] : CNF) 1 1
    (by decide) (by decide) (P06TablePathBoundProof.forceWTraceOne_tableRun ([] : CNF))
  simpa [maxWidth] using h

example : (3 : Nat) ≤ 16 := by
  have h := P06TablePathBoundProof.root_tableRun_length_bound ([[]] : CNF) 1 1
    (by decide) (by decide) (P06TablePathBoundProof.forceWTraceOne_tableRun ([[]] : CNF))
  simpa [maxWidth] using h

example : (3 : Nat) ≤ 18 := by
  have h := P06TablePathBoundProof.root_tableRun_length_bound ([[(0, true)]] : CNF) 1 1
    (by decide) (by decide)
    (P06TablePathBoundProof.forceWTraceOne_tableRun ([[(0, true)]] : CNF))
  simpa [maxWidth] using h

example : acyclicRank ([] : CNF) 1 1 (by decide) (by decide)
    (.selectW ⟨0, by decide⟩) = 15 := by decide

example : acyclicRank ([[]] : CNF) 1 1 (by decide) (by decide)
    (.selectW ⟨0, by decide⟩) = 16 := by decide

example : acyclicRank ([[(0, true)]] : CNF) 1 1 (by decide) (by decide)
    (.selectW ⟨0, by decide⟩) = 18 := by decide

example : (forceWTrace 1 1 0).length = 3 := by decide
