-- Prove2me | solution 1 for P06_EncodedQbfBlockerResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T13:24:16.240471+00:00
-- url     : https://prove2.me/submissions/7f3e10f8-1f22-4288-bc5e-7b80d7a50bf2

import Definitions.hex_fd.hex_83.Def_P06_EncodedQbfBlockerModel

set_option autoImplicit false

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

theorem decode_encode (cnf : CNF) (w x : Nat) (n : Graph cnf w x) :
    decode cnf w x (encode cnf w x n) = n := by
  cases n <;> simp [encode, decode, terminalCode]

theorem encode_decode (cnf : CNF) (w x : Nat) (c : Code cnf w x) :
    encode cnf w x (decode cnf w x c) = c := by
  rcases c with i | i | ⟨i, b⟩ | ⟨i, k⟩ | i | ⟨i, phase, bit⟩ | ⟨i, j⟩ | k
  · rfl
  · rfl
  · cases b <;> rfl
  · fin_cases k <;> rfl
  · rfl
  · cases phase <;> rfl
  · rfl
  · fin_cases k <;> rfl

theorem mem_enumerateCodes (cnf : CNF) (w x : Nat) (c : Code cnf w x) :
    c ∈ enumerateCodes cnf w x := by
  rcases c with i | i | ⟨i, b⟩ | ⟨i, k⟩ | i | ⟨i, phase, bit⟩ | ⟨i, j⟩ | k <;>
    simp [enumerateCodes, terminalCode]

theorem enumerateCodes_length (cnf : CNF) (w x : Nat) :
    (enumerateCodes cnf w x).length =
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 := by
  have productLength {α β : Type} (a : List α) (b : List β) :
      (a.product b).length = a.length * b.length := by
    simpa [SProd.sprod] using List.length_product a b
  simp [enumerateCodes, productLength]
  omega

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

theorem normalizeNode_idempotent (cnf : CNF) (w x : Nat) (n : Graph cnf w x) :
    normalizeNode cnf w x (normalizeNode cnf w x n) = normalizeNode cnf w x n := by
  cases n with
  | grid i j =>
      cases hq : query cnf w x (.grid i j) with
      | none =>
          have hgrid : queryLiteral cnf (.grid i j) = none := by simpa [query] using hq
          by_cases hi : i.val = cnf.length <;>
            simp [normalizeNode, query, hgrid, terminalTarget, hi]
      | some v => simp [normalizeNode, hq]
  | selectW i => simp [normalizeNode, query]
  | selectPair i => simp [normalizeNode, query]
  | forceFirst i => simp [normalizeNode, query]
  | forceSecond i => simp [normalizeNode, query]
  | pairFirstZero i => simp [normalizeNode, query]
  | pairSecondZero i => simp [normalizeNode, query]
  | pairFirstOne i => simp [normalizeNode, query]
  | pairSecondOne i => simp [normalizeNode, query]
  | mainX i => simp [normalizeNode, query]
  | mainMarkerFirst i b => simp [normalizeNode, query]
  | mainMarkerSecond i b => simp [normalizeNode, query]
  | exitZ => simp [normalizeNode, query]
  | ordinaryPositive => simp [normalizeNode, query, terminalTarget]
  | ordinaryNegative => simp [normalizeNode, query, terminalTarget]
  | poison => simp [normalizeNode, query, terminalTarget]

theorem compressedNext_normalized (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x) (b : Bool) :
    normalizeNode cnf w x (compressedNext cnf w x hw hx n b) =
      compressedNext cnf w x hw hx n b :=
  normalizeNode_idempotent cnf w x _

inductive CompressedPoisonRun (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    Graph cnf w x → List (Nat × Bool) → Prop where
  | stop (n : Graph cnf w x) (hq : query cnf w x n = none)
      (hn : normalizeNode cnf w x n = .poison) :
      CompressedPoisonRun cnf w x hw hx n []
  | step (n : Graph cnf w x) (v : Nat) (b : Bool)
      (n' : Graph cnf w x) (rest : List (Nat × Bool))
      (hq : query cnf w x n = some v)
      (hn : compressedNext cnf w x hw hx n b = n')
      (hr : CompressedPoisonRun cnf w x hw hx n' rest) :
      CompressedPoisonRun cnf w x hw hx n ((v, b) :: rest)

theorem run_from_poison_empty (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (tracePrefix : List (Nat × Bool))
    (h : Run cnf w x hw hx (.poison : Graph cnf w x) tracePrefix .poison) :
    tracePrefix = [] := by
  cases h <;> simp [query] at *

theorem run_terminal_component_never_poison (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) {n : Graph cnf w x}
    {tracePrefix : List (Nat × Bool)} {dest : Graph cnf w x}
    (hn : n = .exitZ ∨ n = .ordinaryPositive ∨ n = .ordinaryNegative)
    (hrun : Run cnf w x hw hx n tracePrefix dest) : dest ≠ .poison := by
  induction hrun with
  | stop n hq =>
      intro hsafe
      rcases hn with h | h | h
      · subst n
        simp [query] at hq
      · subst n
        simp [terminalTarget] at hsafe
      · subst n
        simp [terminalTarget] at hsafe
  | step n v b n' dest rest hq hnext hr ih =>
      intro hsafe
      rcases hn with h | h | h
      · subst n
        cases b <;> simp [next] at hnext <;> subst n' <;>
          exact ih (by simp) hsafe
      · subst n
        simp [query] at hq
      · subst n
        simp [query] at hq

theorem run_exitZ_destination_not_poison (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) {tracePrefix : List (Nat × Bool)}
    {dest : Graph cnf w x}
    (hrun : Run cnf w x hw hx (.exitZ : Graph cnf w x) tracePrefix dest) :
    dest ≠ .poison :=
  run_terminal_component_never_poison cnf w x hw hx (Or.inl rfl) hrun

theorem normalize_run_to_raw (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (n : Graph cnf w x) (tracePrefix : List (Nat × Bool))
    (h : Run cnf w x hw hx (normalizeNode cnf w x n) tracePrefix .poison) :
    Run cnf w x hw hx n tracePrefix .poison := by
  cases n with
  | grid i j =>
      by_cases hq : query cnf w x (.grid i j) = none
      · by_cases hi : i.val = cnf.length
        · have hnorm : normalizeNode cnf w x (.grid i j) = .poison := by
            simp [normalizeNode, hq, terminalTarget, hi]
          rw [hnorm] at h
          have htrace := run_from_poison_empty cnf w x hw hx tracePrefix h
          subst tracePrefix
          have htarget : terminalTarget cnf w x (.grid i j) = .poison := by
            simpa [normalizeNode, hq] using hnorm
          simpa [htarget] using (Run.stop (.grid i j) hq)
        · have hnorm : normalizeNode cnf w x (.grid i j) = .exitZ := by
            simp [normalizeNode, hq, terminalTarget, hi]
          rw [hnorm] at h
          have hne := run_exitZ_destination_not_poison cnf w x hw hx h
          exact False.elim (hne rfl)
      · have hnorm : normalizeNode cnf w x (.grid i j) = .grid i j := by
          simp [normalizeNode, hq]
        rw [hnorm] at h
        exact h
  | ordinaryPositive =>
      have hnorm : normalizeNode cnf w x (.ordinaryPositive) = .ordinaryPositive := by
        simp [normalizeNode, query, terminalTarget]
      rw [hnorm] at h
      have hne := run_terminal_component_never_poison cnf w x hw hx
        (Or.inr (Or.inl rfl)) h
      exact False.elim (hne rfl)
  | ordinaryNegative =>
      have hnorm : normalizeNode cnf w x (.ordinaryNegative) = .ordinaryNegative := by
        simp [normalizeNode, query, terminalTarget]
      rw [hnorm] at h
      have hne := run_terminal_component_never_poison cnf w x hw hx
        (Or.inr (Or.inr rfl)) h
      exact False.elim (hne rfl)
  | poison =>
      have hnorm : normalizeNode cnf w x (.poison) = .poison := by
        simp [normalizeNode, query, terminalTarget]
      rw [hnorm] at h
      have htrace := run_from_poison_empty cnf w x hw hx tracePrefix h
      subst tracePrefix
      exact Run.stop .poison (by simp [query])
  | selectW i => simpa [normalizeNode, query] using h
  | selectPair i => simpa [normalizeNode, query] using h
  | forceFirst i => simpa [normalizeNode, query] using h
  | forceSecond i => simpa [normalizeNode, query] using h
  | pairFirstZero i => simpa [normalizeNode, query] using h
  | pairSecondZero i => simpa [normalizeNode, query] using h
  | pairFirstOne i => simpa [normalizeNode, query] using h
  | pairSecondOne i => simpa [normalizeNode, query] using h
  | mainX i => simpa [normalizeNode, query] using h
  | mainMarkerFirst i bit => simpa [normalizeNode, query] using h
  | mainMarkerSecond i bit => simpa [normalizeNode, query] using h
  | exitZ => simpa [normalizeNode, query] using h

theorem run_to_compressed_poison {cnf : CNF} {w x : Nat}
    {hw : 0 < w} {hx : 0 < x} {n dest : Graph cnf w x}
    {tracePrefix : List (Nat × Bool)}
    (h : Run cnf w x hw hx n tracePrefix dest) (hdest : dest = .poison) :
    CompressedPoisonRun cnf w x hw hx (normalizeNode cnf w x n) tracePrefix := by
  induction h with
  | stop n hq =>
      have ht : terminalTarget cnf w x n = .poison := hdest
      have hn : normalizeNode cnf w x n = .poison := by simp [normalizeNode, hq, ht]
      rw [hn]
      exact CompressedPoisonRun.stop .poison (by simp [query]) rfl
  | step n v b n' dest rest hq hnext hr ih =>
      have hnorm : normalizeNode cnf w x n = n := by simp [normalizeNode, hq]
      rw [hnorm]
      exact CompressedPoisonRun.step n v b (normalizeNode cnf w x n') rest hq
        (by simp [compressedNext, hnext]) (ih hdest)

theorem compressed_poison_to_run (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x)
    (tracePrefix : List (Nat × Bool))
    (h : CompressedPoisonRun cnf w x hw hx n tracePrefix) :
    Run cnf w x hw hx n tracePrefix .poison := by
  induction h with
  | stop n hq hn =>
      have htarget : terminalTarget cnf w x n = .poison := by
        simpa [normalizeNode, hq] using hn
      simpa [htarget] using (Run.stop n hq)
  | step n v b n' rest hq hn hchild ih =>
      let raw := next cnf w x hw hx n b
      have hnorm : normalizeNode cnf w x raw = n' := by
        simpa [compressedNext, raw] using hn
      have hraw : Run cnf w x hw hx (normalizeNode cnf w x raw) rest .poison := by
        rw [hnorm]
        exact ih
      have hrun := normalize_run_to_raw cnf w x hw hx raw rest hraw
      exact Run.step n v b raw .poison rest hq rfl hrun

theorem encodedRun_to_compressedPoison {cnf : CNF} {w x : Nat}
    {hw : 0 < w} {hx : 0 < x} {n dest : Graph cnf w x}
    {tracePrefix : List (Nat × Bool)}
    (h : EncodedRun cnf w x hw hx n tracePrefix dest) (hdest : dest = .poison) :
    CompressedPoisonRun cnf w x hw hx n tracePrefix := by
  induction h with
  | stop n hq => exact CompressedPoisonRun.stop n hq hdest
  | step n v b n' dest rest hq hn hr ih =>
      exact CompressedPoisonRun.step n v b n' rest hq hn (ih hdest)

theorem encodedRun_iff_compressedPoison (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x)
    (tracePrefix : List (Nat × Bool)) :
    (EncodedRun cnf w x hw hx n tracePrefix .poison) ↔
      CompressedPoisonRun cnf w x hw hx n tracePrefix := by
  constructor
  · intro h
    exact encodedRun_to_compressedPoison h rfl
  · intro h
    induction h with
    | stop n hq hn =>
        have hstop : EncodedRun cnf w x hw hx n [] (normalizeNode cnf w x n) :=
          EncodedRun.stop n hq
        rw [hn] at hstop
        exact hstop
    | step n v b n' rest hq hn hr ih =>
        exact EncodedRun.step n v b n' .poison rest hq hn ih

theorem original_poison_trace_iff_compressed (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x)
    (tracePrefix : List (Nat × Bool)) :
    (Run cnf w x hw hx n tracePrefix .poison) ↔
      CompressedPoisonRun cnf w x hw hx (normalizeNode cnf w x n) tracePrefix := by
  constructor
  · intro h
    exact run_to_compressed_poison h rfl
  · intro h
    have hr := compressed_poison_to_run cnf w x hw hx
      (normalizeNode cnf w x n) tracePrefix h
    exact normalize_run_to_raw cnf w x hw hx n tracePrefix hr

theorem compressedNext_rank_lt_of_query (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x)
    (v : Nat) (b : Bool) (hq : query cnf w x n = some v) :
    acyclicRank cnf w x hw hx (compressedNext cnf w x hw hx n b) <
      acyclicRank cnf w x hw hx n :=
  compressedNext_rank_lt cnf w x hw hx n v b hq

theorem normalizedCodes_member (cnf : CNF) (w x : Nat) (c : Code cnf w x)
    (hc : normalizeNode cnf w x (decode cnf w x c) = decode cnf w x c) :
    c ∈ normalizedCodes cnf w x := by
  exact List.mem_filter.mpr ⟨mem_enumerateCodes cnf w x c,
    of_decide_eq_true (by simpa using hc)⟩

theorem normalizedRows_length_le (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) :
    (normalizedRows cnf w x hw hx).length ≤
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 := by
  simpa [normalizedRows, normalizedCodes, enumerateCodes_length] using
    (List.length_filter_le (fun c : Code cnf w x =>
      decide (normalizeNode cnf w x (decode cnf w x c) = decode cnf w x c))
      (enumerateCodes cnf w x))

theorem normalizedNode_queryless_sink (cnf : CNF) (w x : Nat)
    (n : Graph cnf w x) (hn : normalizeNode cnf w x n = n)
    (hq : query cnf w x n = none) :
    n = .ordinaryPositive ∨ n = .ordinaryNegative ∨ n = .poison := by
  cases n with
  | grid i j =>
      have ht : terminalTarget cnf w x (.grid i j) = .grid i j := by
        simpa [normalizeNode, hq] using hn
      simp only [terminalTarget] at ht
      split at ht <;> cases ht
  | ordinaryPositive => exact Or.inl rfl
  | ordinaryNegative => exact Or.inr (Or.inl rfl)
  | poison => exact Or.inr (Or.inr rfl)
  | selectW i => simp [query] at hq
  | selectPair i => simp [query] at hq
  | forceFirst i => simp [query] at hq
  | forceSecond i => simp [query] at hq
  | pairFirstZero i => simp [query] at hq
  | pairSecondZero i => simp [query] at hq
  | pairFirstOne i => simp [query] at hq
  | pairSecondOne i => simp [query] at hq
  | mainX i => simp [query] at hq
  | mainMarkerFirst i b => simp [query] at hq
  | mainMarkerSecond i b => simp [query] at hq
  | exitZ => simp [query] at hq

theorem normalizedRows_contains_node (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x)
    (hn : normalizeNode cnf w x n = n) :
    ∃ row ∈ normalizedRows cnf w x hw hx, row.source = encode cnf w x n := by
  let c := encode cnf w x n
  have hnormalized : normalizeNode cnf w x (decode cnf w x c) = decode cnf w x c := by
    simpa [c, decode_encode] using hn
  have hfilter : c ∈ normalizedCodes cnf w x := normalizedCodes_member cnf w x c hnormalized
  refine ⟨encodedRow cnf w x hw hx c, List.mem_map.mpr ⟨c, hfilter, rfl⟩, ?_⟩
  rfl

theorem normalizedRows_have_only_three_sinks (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (row : EncodedRow cnf w x)
    (hr : row ∈ normalizedRows cnf w x hw hx) (hq : row.label = none) :
    decode cnf w x row.source = .ordinaryPositive ∨
      decode cnf w x row.source = .ordinaryNegative ∨
      decode cnf w x row.source = .poison := by
  rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
  have hn : normalizeNode cnf w x (decode cnf w x c) = decode cnf w x c :=
    of_decide_eq_true (List.mem_filter.mp hc).2
  exact normalizedNode_queryless_sink cnf w x (decode cnf w x c) hn (by
    simpa [encodedRow] using hq)

theorem normalizedRow_shape (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x)
    (row : EncodedRow cnf w x) (hrow : row ∈ normalizedRows cnf w x hw hx) :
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

theorem normalizedRows_find_node (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (n : Graph cnf w x)
    (hn : normalizeNode cnf w x n = n) :
    ∃ row ∈ normalizedRows cnf w x hw hx,
      row.source = encode cnf w x n ∧ row.label = query cnf w x n ∧
      row.whenFalse = encode cnf w x (compressedNext cnf w x hw hx n false) ∧
      row.whenTrue = encode cnf w x (compressedNext cnf w x hw hx n true) := by
  obtain ⟨row, hrow, hsource⟩ := normalizedRows_contains_node cnf w x hw hx n hn
  rcases List.mem_map.mp hrow with ⟨c, hc, rfl⟩
  have hcode : c = encode cnf w x n := hsource
  subst c
  refine ⟨encodedRow cnf w x hw hx (encode cnf w x n),
    List.mem_map.mpr ⟨encode cnf w x n, hc, rfl⟩, rfl, ?_⟩
  simp [encodedRow, decode_encode]

theorem normalizedRows_successors_present (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (row : EncodedRow cnf w x)
    (hr : row ∈ normalizedRows cnf w x hw hx) :
    (∃ left ∈ normalizedRows cnf w x hw hx, left.source = row.whenFalse) ∧
    (∃ right ∈ normalizedRows cnf w x hw hx, right.source = row.whenTrue) := by
  rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
  let n := decode cnf w x c
  obtain ⟨left, hl, hleft⟩ := normalizedRows_contains_node cnf w x hw hx
    (compressedNext cnf w x hw hx n false) (compressedNext_normalized cnf w x hw hx n false)
  obtain ⟨right, hr, hright⟩ := normalizedRows_contains_node cnf w x hw hx
    (compressedNext cnf w x hw hx n true) (compressedNext_normalized cnf w x hw hx n true)
  exact ⟨⟨left, hl, by simpa [encodedRow, n] using hleft⟩,
    ⟨right, hr, by simpa [encodedRow, n] using hright⟩⟩

theorem normalizedRows_edges_acyclic (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (row : EncodedRow cnf w x)
    (hrow : row ∈ normalizedRows cnf w x hw hx) (v : Nat)
    (hlabel : row.label = some v) :
    acyclicRank cnf w x hw hx (decode cnf w x row.whenFalse) <
      acyclicRank cnf w x hw hx (decode cnf w x row.source) ∧
    acyclicRank cnf w x hw hx (decode cnf w x row.whenTrue) <
      acyclicRank cnf w x hw hx (decode cnf w x row.source) := by
  rcases List.mem_map.mp hrow with ⟨c, hc, rfl⟩
  simp only [encodedRow, decode_encode] at hlabel ⊢
  exact ⟨compressedNext_rank_lt cnf w x hw hx _ v false hlabel,
    compressedNext_rank_lt cnf w x hw hx _ v true hlabel⟩

theorem tableRun_to_encodedRun (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (table : List (EncodedRow cnf w x))
    {source dest : Code cnf w x} {tracePrefix : List (Nat × Bool)}
    (hrun : TableRun cnf w x hw hx table source tracePrefix dest)
    (hrows : ∀ row, row ∈ table → row ∈ normalizedRows cnf w x hw hx) :
    EncodedRun cnf w x hw hx (decode cnf w x source) tracePrefix (decode cnf w x dest) := by
  induction hrun with
  | stop row hrow hlabel =>
      have hshape := normalizedRow_shape cnf w x hw hx row (hrows row hrow)
      have hquery : query cnf w x (decode cnf w x row.source) = none := by
        rw [← hshape.1]
        exact hlabel
      have hstop := EncodedRun.stop (hw := hw) (hx := hx)
        (decode cnf w x row.source) hquery
      rw [hshape.2.2.2] at hstop
      exact hstop
  | @step row v b rest dest hrow hlabel htail ih =>
      have hshape := normalizedRow_shape cnf w x hw hx row (hrows row hrow)
      have hquery : query cnf w x (decode cnf w x row.source) = some v := by
        rw [← hshape.1]
        exact hlabel
      cases b with
      | false =>
          have hnext : decode cnf w x row.whenFalse =
              compressedNext cnf w x hw hx (decode cnf w x row.source) false := by
            rw [hshape.2.1, decode_encode]
          change EncodedRun cnf w x hw hx (decode cnf w x row.whenFalse)
            rest (decode cnf w x dest) at ih
          rw [hnext] at ih
          exact EncodedRun.step (decode cnf w x row.source) v false
            (compressedNext cnf w x hw hx (decode cnf w x row.source) false)
            (decode cnf w x dest) rest hquery rfl ih
      | true =>
          have hnext : decode cnf w x row.whenTrue =
              compressedNext cnf w x hw hx (decode cnf w x row.source) true := by
            rw [hshape.2.2.1, decode_encode]
          change EncodedRun cnf w x hw hx (decode cnf w x row.whenTrue)
            rest (decode cnf w x dest) at ih
          rw [hnext] at ih
          exact EncodedRun.step (decode cnf w x row.source) v true
            (compressedNext cnf w x hw hx (decode cnf w x row.source) true)
            (decode cnf w x dest) rest hquery rfl ih

theorem encodedRun_to_tableRun (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) {source dest : Graph cnf w x}
    {tracePrefix : List (Nat × Bool)}
    (hnorm : normalizeNode cnf w x source = source)
    (hdest : normalizeNode cnf w x dest = dest)
    (hrun : EncodedRun cnf w x hw hx source tracePrefix dest) :
    TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
      (encode cnf w x source) tracePrefix (encode cnf w x dest) := by
  induction hrun with
  | stop n hquery =>
      obtain ⟨row, hrow, hsource, hlabel, _, _⟩ :=
        normalizedRows_find_node cnf w x hw hx n hnorm
      have hlabelNone : row.label = none := by simpa [hquery] using hlabel
      simpa [hsource, hnorm] using
        (TableRun.stop (hw := hw) (hx := hx) row hrow hlabelNone)
  | @step n v b n' dest rest hquery hnext htail ih =>
      have hn : normalizeNode cnf w x n = n := by simp [normalizeNode, hquery]
      have hchild : normalizeNode cnf w x n' = n' := by
        rw [← hnext]
        exact compressedNext_normalized cnf w x hw hx n b
      obtain ⟨row, hrow, hsource, hlabel, hfalse, htrue⟩ :=
        normalizedRows_find_node cnf w x hw hx n hn
      have hlabel' : row.label = some v := by simpa [hquery] using hlabel
      have htail' := ih hchild hdest
      cases b with
      | false =>
          have htail'' : TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
              row.whenFalse rest (encode cnf w x dest) := by
            rw [hfalse]
            simpa [hnext] using htail'
          simpa [hsource] using
            (TableRun.step row v false rest (encode cnf w x dest) hrow hlabel' htail'')
      | true =>
          have htail'' : TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
              row.whenTrue rest (encode cnf w x dest) := by
            rw [htrue]
            simpa [hnext] using htail'
          simpa [hsource] using
            (TableRun.step row v true rest (encode cnf w x dest) hrow hlabel' htail'')

theorem tableRun_iff_encodedRun_poison (cnf : CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (tracePrefix : List (Nat × Bool)) :
    TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
      (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix (encode cnf w x .poison) ↔
    EncodedRun cnf w x hw hx (.selectW ⟨0, hw⟩) tracePrefix .poison := by
  constructor
  · intro h
    have hrun := tableRun_to_encodedRun cnf w x hw hx
      (normalizedRows cnf w x hw hx) h (fun _ hr => hr)
    simpa [decode_encode] using hrun
  · intro h
    exact encodedRun_to_tableRun cnf w x hw hx
      (by simp [normalizeNode, query])
      (by simp [normalizeNode, query, terminalTarget]) h

theorem chosenVariables_eq_of_agree (w x : Nat) (a a₀ : Nat → Bool)
    (hagrees : ∀ i, i < x → a i = a₀ i) :
    chosenVariables w x a = chosenVariables w x a₀ := by
  unfold chosenVariables
  congr 1
  apply Finset.image_congr
  intro i hi
  simp only [Finset.mem_coe, Finset.mem_range] at hi
  change mainMarker w i (!a i) = mainMarker w i (!a₀ i)
  rw [hagrees i hi]

theorem selected_root_poison_iff_satisfyingExtension
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (a₀ : Nat → Bool)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    (∃ tracePrefix, Run cnf w x hw hx (.selectW ⟨0, hw⟩) tracePrefix .poison ∧
      ∀ v ∈ chosenVariables w x a₀, ¬ Conflict tracePrefix v) ↔
    ∃ a : Nat → Bool, cnfSatisfied a cnf = true ∧
      ∀ i, i < x → a i = a₀ i := by
  constructor
  · rintro ⟨tracePrefix, hrun, hfree⟩
    exact selected_root_poison_soundness cnf w x hw hx hxw a₀ hvars tracePrefix hrun hfree
  · rintro ⟨a, hsat, hagrees⟩
    obtain ⟨tracePrefix, hrun, hfree⟩ :=
      satisfyingAssignment_gives_selectedConflictFree_rootRun
        a cnf w x hw hx hxw hvars hsat
    have heq := chosenVariables_eq_of_agree w x a a₀ hagrees
    exact ⟨tracePrefix, hrun, by simpa [heq] using hfree⟩

theorem chosen_strongBlock_iff_no_satisfyingExtension
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (a₀ : Nat → Bool)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    StronglyBlocksPoison cnf w x hw hx (chosenVariables w x a₀) ↔
      ∀ a : Nat → Bool, (∀ i, i < x → a i = a₀ i) → cnfSatisfied a cnf = false := by
  classical
  constructor
  · intro hblock a hagrees
    cases hsat : cnfSatisfied a cnf with
    | false => rfl
    | true =>
        obtain ⟨tracePrefix, hrun, hfree⟩ :=
          (selected_root_poison_iff_satisfyingExtension cnf w x hw hx hxw a₀ hvars).2
            ⟨a, hsat, hagrees⟩
        obtain ⟨v, hv, hconf⟩ := hblock tracePrefix hrun
        exact False.elim (hfree v hv hconf)
  · intro hnone tracePrefix hrun
    by_contra hnot
    have hfree : ∀ v, v ∈ chosenVariables w x a₀ → ¬ Conflict tracePrefix v := by
      intro v hv hc
      exact hnot ⟨v, hv, hc⟩
    obtain ⟨a, hsat, hagrees⟩ :=
      (selected_root_poison_iff_satisfyingExtension cnf w x hw hx hxw a₀ hvars).1
        ⟨tracePrefix, hrun, hfree⟩
    have hfalse := hnone a hagrees
    rw [hsat] at hfalse
    cases hfalse

theorem bounded_strongBlock_iff_exists_universal_unsat
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    (∃ selected : Finset Nat, selected.card ≤ w + x ∧
      StronglyBlocksPoison cnf w x hw hx selected) ↔
    ∃ a₀ : Nat → Bool, ∀ a : Nat → Bool,
      (∀ i, i < x → a i = a₀ i) → cnfSatisfied a cnf = false := by
  constructor
  · rintro ⟨selected, hbudget, hblock⟩
    let a₀ := selectedExistentialAssignment w selected
    have hshape := strongBlock_budget_forces_shape cnf w x hw hx selected hblock hbudget
    have hblockChosen : StronglyBlocksPoison cnf w x hw hx (chosenVariables w x a₀) := by
      change StronglyBlocksPoison cnf w x hw hx
        (chosenVariables w x (selectedExistentialAssignment w selected))
      rw [← hshape]
      exact hblock
    exact ⟨a₀, (chosen_strongBlock_iff_no_satisfyingExtension
      cnf w x hw hx hxw a₀ hvars).1 hblockChosen⟩
  · rintro ⟨a₀, hnone⟩
    refine ⟨chosenVariables w x a₀, ?_, ?_⟩
    · rw [chosenVariables_card]
    · exact (chosen_strongBlock_iff_no_satisfyingExtension
        cnf w x hw hx hxw a₀ hvars).2 hnone

theorem bounded_strongBlock_iff_finite_qbf
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    (∃ selected : Finset Nat, selected.card ≤ w + x ∧
      StronglyBlocksPoison cnf w x hw hx selected) ↔
    ∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
      cnfSatisfied (mergeFiniteAssignments w x hxw ex univ) cnf = false := by
  rw [bounded_strongBlock_iff_exists_universal_unsat cnf w x hw hx hxw hvars]
  constructor
  · rintro ⟨a₀, hnone⟩
    let ex : Fin x → Bool := fun i => a₀ i.val
    refine ⟨ex, ?_⟩
    intro univ
    apply hnone (mergeFiniteAssignments w x hxw ex univ)
    intro i hi
    simp [mergeFiniteAssignments, hi, ex]
  · rintro ⟨ex, hnone⟩
    let a₀ := mergeFiniteAssignments w x hxw ex (fun _ => false)
    refine ⟨a₀, ?_⟩
    intro a hagrees
    let univ : Fin (w - x) → Bool := fun i => a (x + i.val)
    have hmerge : ∀ i, i < w → mergeFiniteAssignments w x hxw ex univ i = a i := by
      intro i hi
      by_cases hix : i < x
      · have ha := hagrees i hix
        simpa [mergeFiniteAssignments, hix, a₀] using ha.symm
      · have hxi : x ≤ i := by omega
        have hsum : x + (i - x) = i := Nat.add_sub_of_le hxi
        simp [mergeFiniteAssignments, hix, hi, univ, hsum]
    have heval := cnfSatisfied_congr_on_bounded
      (mergeFiniteAssignments w x hxw ex univ) a cnf w hvars hmerge
    rw [← heval]
    exact hnone univ

theorem tableRun_iff_finite_qbf
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    (∃ selected : Finset Nat, selected.card ≤ w + x ∧
      ∀ tracePrefix, TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
          (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix (encode cnf w x .poison) →
        ∃ v ∈ selected, Conflict tracePrefix v) ↔
    (∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
      cnfSatisfied (mergeFiniteAssignments w x hxw ex univ) cnf = false) := by
  have hroot (selected : Finset Nat) :
      StronglyBlocksPoison cnf w x hw hx selected ↔
        ∀ tracePrefix, TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
          (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix (encode cnf w x .poison) →
          ∃ v ∈ selected, Conflict tracePrefix v := by
    constructor
    · intro hb tracePrefix htable
      have hencoded := (tableRun_iff_encodedRun_poison cnf w x hw hx tracePrefix).mp htable
      have hcompressed := (encodedRun_iff_compressedPoison cnf w x hw hx
        (.selectW ⟨0, hw⟩) tracePrefix).mp hencoded
      have hnormalized : CompressedPoisonRun cnf w x hw hx
          (normalizeNode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix := by
        rw [show normalizeNode cnf w x (.selectW ⟨0, hw⟩) = .selectW ⟨0, hw⟩ by
          simp [normalizeNode, query]]
        exact hcompressed
      exact hb tracePrefix ((original_poison_trace_iff_compressed cnf w x hw hx
        (.selectW ⟨0, hw⟩) tracePrefix).mpr hnormalized)
    · intro hb tracePrefix hrun
      have hcompressed := (original_poison_trace_iff_compressed cnf w x hw hx
        (.selectW ⟨0, hw⟩) tracePrefix).mp hrun
      have hroot : CompressedPoisonRun cnf w x hw hx (.selectW ⟨0, hw⟩) tracePrefix := by
        simpa [normalizeNode, query] using hcompressed
      have hencoded := (encodedRun_iff_compressedPoison cnf w x hw hx
        (.selectW ⟨0, hw⟩) tracePrefix).mpr hroot
      exact hb tracePrefix ((tableRun_iff_encodedRun_poison cnf w x hw hx tracePrefix).mpr hencoded)
  rw [← bounded_strongBlock_iff_finite_qbf cnf w x hw hx hxw hvars]
  constructor
  · rintro ⟨selected, hcard, htable⟩
    exact ⟨selected, hcard, (hroot selected).mpr htable⟩
  · rintro ⟨selected, hcard, hblock⟩
    exact ⟨selected, hcard, (hroot selected).mp hblock⟩

theorem P06_EncodedQbfBlockerResult
    (cnf : CNF) (w x : Nat) (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    ((∃ selected : Finset Nat, selected.card ≤ w + x ∧
      ∀ tracePrefix, TableRun cnf w x hw hx (normalizedRows cnf w x hw hx)
          (encode cnf w x (.selectW ⟨0, hw⟩)) tracePrefix (encode cnf w x .poison) →
        ∃ v ∈ selected, Conflict tracePrefix v) ↔
      ∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
        cnfSatisfied (mergeFiniteAssignments w x hxw ex univ) cnf = false) ∧
    (normalizedRows cnf w x hw hx).length ≤
      3 * w + 10 * x + (cnf.length + 1) * (maxWidth cnf + 1) + 4 ∧
    (∀ n : Graph cnf w x, normalizeNode cnf w x n = n →
      ∃ row ∈ normalizedRows cnf w x hw hx, row.source = encode cnf w x n) ∧
    (∀ row, row ∈ normalizedRows cnf w x hw hx → row.label = none →
      decode cnf w x row.source = .ordinaryPositive ∨
      decode cnf w x row.source = .ordinaryNegative ∨
      decode cnf w x row.source = .poison) ∧
    (∀ row, row ∈ normalizedRows cnf w x hw hx → ∀ v, row.label = some v →
      acyclicRank cnf w x hw hx (decode cnf w x row.whenFalse) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source) ∧
      acyclicRank cnf w x hw hx (decode cnf w x row.whenTrue) <
        acyclicRank cnf w x hw hx (decode cnf w x row.source)) ∧
    (∀ row, row ∈ normalizedRows cnf w x hw hx →
      (∃ left ∈ normalizedRows cnf w x hw hx, left.source = row.whenFalse) ∧
      (∃ right ∈ normalizedRows cnf w x hw hx, right.source = row.whenTrue)) := by
  refine ⟨tableRun_iff_finite_qbf cnf w x hw hx hxw hvars,
    normalizedRows_length_le cnf w x hw hx,
    normalizedRows_contains_node cnf w x hw hx,
    normalizedRows_have_only_three_sinks cnf w x hw hx,
    normalizedRows_edges_acyclic cnf w x hw hx,
    normalizedRows_successors_present cnf w x hw hx⟩

end QueryDAG.ExplicitReductionDAG

/-- Platform theorem with the full table-blocking and normalized table contract. -/
theorem solution
    (cnf : QueryDAG.FiniteGridChecker.CNF) (w x : Nat)
    (hw : 0 < w) (hx : 0 < x) (hxw : x ≤ w)
    (hvars : ∀ clause, clause ∈ cnf → ∀ lit, lit ∈ clause → lit.1 < w) :
    ((∃ selected : Finset Nat, selected.card ≤ w + x ∧
      ∀ tracePrefix, QueryDAG.ExplicitReductionDAG.TableRun cnf w x hw hx
          (QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx)
          (QueryDAG.ExplicitReductionDAG.encode cnf w x
            (.selectW ⟨0, hw⟩)) tracePrefix
          (QueryDAG.ExplicitReductionDAG.encode cnf w x .poison) →
        ∃ v ∈ selected, QueryDAG.ExplicitReductionDAG.Conflict tracePrefix v) ↔
      ∃ ex : Fin x → Bool, ∀ univ : Fin (w - x) → Bool,
        QueryDAG.FiniteGridChecker.cnfSatisfied
          (QueryDAG.ExplicitReductionDAG.mergeFiniteAssignments w x hxw ex univ) cnf = false) ∧
    (QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx).length ≤
      3 * w + 10 * x + (cnf.length + 1) *
        (QueryDAG.FiniteGridChecker.maxWidth cnf + 1) + 4 ∧
    (∀ n : QueryDAG.ExplicitReductionDAG.Graph cnf w x,
      QueryDAG.ExplicitReductionDAG.normalizeNode cnf w x n = n →
      ∃ row ∈ QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx,
        row.source = QueryDAG.ExplicitReductionDAG.encode cnf w x n) ∧
    (∀ row, row ∈ QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx →
      row.label = none →
      QueryDAG.ExplicitReductionDAG.decode cnf w x row.source =
        QueryDAG.ExplicitReductionDAG.Node.ordinaryPositive ∨
      QueryDAG.ExplicitReductionDAG.decode cnf w x row.source =
        QueryDAG.ExplicitReductionDAG.Node.ordinaryNegative ∨
      QueryDAG.ExplicitReductionDAG.decode cnf w x row.source =
        QueryDAG.ExplicitReductionDAG.Node.poison) ∧
    (∀ row, row ∈ QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx →
      ∀ v, row.label = some v →
      QueryDAG.ExplicitReductionDAG.acyclicRank cnf w x hw hx
        (QueryDAG.ExplicitReductionDAG.decode cnf w x row.whenFalse) <
        QueryDAG.ExplicitReductionDAG.acyclicRank cnf w x hw hx
          (QueryDAG.ExplicitReductionDAG.decode cnf w x row.source) ∧
      QueryDAG.ExplicitReductionDAG.acyclicRank cnf w x hw hx
        (QueryDAG.ExplicitReductionDAG.decode cnf w x row.whenTrue) <
        QueryDAG.ExplicitReductionDAG.acyclicRank cnf w x hw hx
          (QueryDAG.ExplicitReductionDAG.decode cnf w x row.source)) ∧
    (∀ row, row ∈ QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx →
      (∃ left ∈ QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx,
        left.source = row.whenFalse) ∧
      (∃ right ∈ QueryDAG.ExplicitReductionDAG.normalizedRows cnf w x hw hx,
        right.source = row.whenTrue)) := by
  exact QueryDAG.ExplicitReductionDAG.P06_EncodedQbfBlockerResult
    cnf w x hw hx hxw hvars

namespace QueryDAG.ExplicitReductionDAG
open QueryDAG.FiniteGridChecker

example :
    ¬ (∃ selected : Finset Nat, selected.card ≤ 1 + 1 ∧
      ∀ tracePrefix, TableRun ([] : CNF) 1 1 (by omega) (by omega)
          (normalizedRows [] 1 1 (by omega) (by omega))
          (encode [] 1 1 (.selectW ⟨0, by omega⟩)) tracePrefix
          (encode [] 1 1 .poison) →
        ∃ v ∈ selected, Conflict tracePrefix v) := by
  intro h
  have hqbf := (tableRun_iff_finite_qbf
    ([] : CNF) 1 1 (by omega) (by omega) (by omega)
    (by intro clause hcl; simp at hcl)).mp h
  simp [cnfSatisfied] at hqbf

example :
    ∃ selected : Finset Nat, selected.card ≤ 1 + 1 ∧
      ∀ tracePrefix, TableRun ([[]] : CNF) 1 1 (by omega) (by omega)
          (normalizedRows [[]] 1 1 (by omega) (by omega))
          (encode [[]] 1 1 (.selectW ⟨0, by omega⟩)) tracePrefix
          (encode [[]] 1 1 .poison) →
        ∃ v ∈ selected, Conflict tracePrefix v := by
  apply (tableRun_iff_finite_qbf
    ([[]] : CNF) 1 1 (by omega) (by omega) (by omega)
    (by
      intro clause hcl lit hl
      simp only [List.mem_singleton] at hcl
      subst clause
      simp at hl)).mpr
  refine ⟨fun _ => false, ?_⟩
  intro univ
  simp [cnfSatisfied, clauseSatisfied]

end QueryDAG.ExplicitReductionDAG

#check _root_.solution
#print axioms _root_.solution
