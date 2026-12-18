-- Prove2me | solution 1 for P06_FiniteCNFQueryGrid
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T09:54:16.10307+00:00
-- url     : https://prove2.me/submissions/a0ab2f40-6382-4f90-95a4-368b1e1004ac

import Definitions.hex_f6.hex_d9.Def_P06_FiniteCNFGridModel

namespace QueryDAG.FiniteGridChecker

theorem clause_length_le_maxWidth (cnf : CNF) (clause : List Literal)
    (h : clause ∈ cnf) : clause.length ≤ maxWidth cnf := by
  induction cnf with
  | nil => simp at h
  | cons first rest ih =>
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_max_left _ _
      · exact (ih h).trans (Nat.le_max_right _ _)

theorem head_drop_mem {α : Type*} (xs : List α) (i : Nat)
    (head : α) (tail : List α) (h : xs.drop i = head :: tail) : head ∈ xs := by
  induction i generalizing xs with
  | zero => simp at h; simpa [h]
  | succ i ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
          have h' : xs.drop i = head :: tail := by simpa using h
          exact List.mem_cons_of_mem x (ih xs h')


theorem node_card (clauseCount width : Nat) :
    Fintype.card (Node clauseCount width) = (clauseCount + 1) * (width + 1) + 2 := by
  rw [Fintype.card_congr (nodeEquiv clauseCount width)]
  simp

theorem queryLiteral_shape (cnf : CNF)
    (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1))
    (lit : Literal)
    (h : queryLiteral cnf (.grid i j) = some lit) :
    ∃ clause rest tail,
      cnf.drop i.val = clause :: rest ∧ clause.drop j.val = lit :: tail := by
  cases hdrop : cnf.drop i.val with
  | nil => simp [queryLiteral, residualAt, hdrop] at h
  | cons clause rest =>
      cases hclause : clause.drop j.val with
      | nil => simp [queryLiteral, residualAt, hdrop, hclause] at h
      | cons current tail =>
          simp [queryLiteral, residualAt, hdrop, hclause] at h
          subst current
          exact ⟨clause, rest, tail, rfl, hclause⟩
theorem queryLiteral_bounds (cnf : CNF)
    (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1))
    (lit : Literal)
    (h : queryLiteral cnf (.grid i j) = some lit) :
    i.val < cnf.length ∧ j.val < maxWidth cnf := by
  cases hd : cnf.drop i.val with
  | nil => simp [queryLiteral, residualAt, hd] at h
  | cons clause rest =>
      cases hc : clause.drop j.val with
      | nil => simp [queryLiteral, residualAt, hd, hc] at h
      | cons current tail =>
          simp [queryLiteral, residualAt, hd, hc] at h
          have hiPos : 0 < (cnf.drop i.val).length := by rw [hd]; simp
          have hi : i.val < cnf.length := by
            simpa [List.length_drop, Nat.sub_pos_iff_lt] using hiPos
          have hjPos : 0 < (clause.drop j.val).length := by rw [hc]; simp
          have hj : j.val < clause.length := by
            simpa [List.length_drop, Nat.sub_pos_iff_lt] using hjPos
          have hmem : clause ∈ cnf := head_drop_mem cnf i.val clause rest hd
          exact ⟨hi, lt_of_lt_of_le hj (clause_length_le_maxWidth cnf clause hmem)⟩

theorem residualAt_emptyClause_of_no_query (cnf : CNF)
    (i : Fin (cnf.length + 1)) (j : Fin (maxWidth cnf + 1))
    (hi : i.val < cnf.length)
    (hq : queryLiteral cnf (.grid i j) = none) :
    ∃ rest, residualAt cnf i.val j.val = [] :: rest := by
  have hdropNe : cnf.drop i.val ≠ [] := by
    intro hdrop
    have hlen : (cnf.drop i.val).length = 0 := by simp [hdrop]
    have hsub : cnf.length - i.val = 0 := by
      simpa [List.length_drop] using hlen
    have hle : cnf.length ≤ i.val := Nat.sub_eq_zero_iff_le.mp hsub
    exact (Nat.not_le_of_gt hi) hle
  cases hdrop : cnf.drop i.val with
  | nil => exact False.elim (hdropNe hdrop)
  | cons clause rest =>
      cases hclause : clause.drop j.val with
      | nil => exact ⟨rest, by simp [residualAt, hdrop, hclause]⟩
      | cons lit tail =>
          have : some lit = none := by
            simpa [queryLiteral, residualAt, hdrop, hclause] using hq
          cases this

theorem residualAt_false_branch (cnf : CNF) (i j : Nat)
    (clause : List Literal) (rest : CNF)
    (hcur : cnf.drop i = clause :: rest) :
    residualAt cnf i (j + 1) = clause.drop (j + 1) :: rest := by
  simp [residualAt, hcur]

theorem residualAt_true_branch (cnf : CNF) (i : Nat)
    (clause : List Literal) (rest : CNF)
    (hcur : cnf.drop i = clause :: rest) :
    residualAt cnf (i + 1) 0 = rest := by
  have hnext : cnf.drop (i + 1) = rest := by
    calc
      cnf.drop (i + 1) = (cnf.drop i).drop 1 := by rw [← List.drop_drop]
      _ = rest := by rw [hcur]; rfl
  cases rest <;> simp [residualAt, hnext]

theorem queryLiteral_of_residual_head (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (lit : Literal) (tail : List Literal) (rest : CNF)
    (hres : residualAt cnf i.val j.val = (lit :: tail) :: rest) :
    queryLiteral cnf (.grid i j) = some lit := by
  simp [queryLiteral, hres]

theorem nextOnTrue_tracks_residual (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hi : i.val < cnf.length) (clause : List Literal) (rest : CNF)
    (hcur : cnf.drop i.val = clause :: rest) :
    residualAt cnf (nextOnTrue cnf width i j hi).1.val
      (nextOnTrue cnf width i j hi).2.val = rest := by
  simpa [nextOnTrue] using residualAt_true_branch cnf i.val clause rest hcur

theorem nextOnFalse_tracks_residual (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hj : j.val < width) (clause : List Literal) (rest : CNF)
    (lit : Literal) (tail : List Literal)
    (hcur : cnf.drop i.val = clause :: rest)
    (hclause : clause.drop j.val = lit :: tail) :
    residualAt cnf (nextOnFalse cnf width i j hj).1.val
      (nextOnFalse cnf width i j hj).2.val = tail :: rest := by
  have htail : clause.drop (j.val + 1) = tail := by
    calc
      clause.drop (j.val + 1) = (clause.drop j.val).drop 1 := by
        rw [← List.drop_drop]
      _ = tail := by rw [hclause]; rfl
  simpa [nextOnFalse] using
    (calc
      residualAt cnf i.val (j.val + 1) = clause.drop (j.val + 1) :: rest :=
        residualAt_false_branch cnf i.val j.val clause rest hcur
      _ = tail :: rest := by rw [htail])

theorem nextOnFalse_rank_lt (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hj : j.val < width) :
    rank cnf width (.grid (nextOnFalse cnf width i j hj).1
      (nextOnFalse cnf width i j hj).2) <
      rank cnf width (.grid i j) := by
  have hsub : width - (j.val + 1) < width - j.val := by
    rw [Nat.sub_succ]
    exact Nat.sub_lt (Nat.sub_pos_of_lt hj) Nat.zero_lt_one
  simpa [rank, nextOnFalse] using
    Nat.add_lt_add_left hsub ((cnf.length - i.val) * (width + 1))

theorem nextOnTrue_rank_lt (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hi : i.val < cnf.length) :
    rank cnf width (.grid (nextOnTrue cnf width i j hi).1
      (nextOnTrue cnf width i j hi).2) <
      rank cnf width (.grid i j) := by
  have hpos : 0 < cnf.length - i.val := Nat.sub_pos_of_lt hi
  have hA : cnf.length - (i.val + 1) + 1 = cnf.length - i.val := by
    rw [Nat.sub_succ]
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hpos.ne')
  have hsmall : width < (width + 1) + (width - j.val) :=
    lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  calc
    rank cnf width (.grid (nextOnTrue cnf width i j hi).1
      (nextOnTrue cnf width i j hi).2) =
        (cnf.length - (i.val + 1)) * (width + 1) + width := by
          simp [rank, nextOnTrue]
    _ < (cnf.length - (i.val + 1)) * (width + 1) +
        ((width + 1) + (width - j.val)) :=
          Nat.add_lt_add_left hsmall _
    _ = (cnf.length - i.val) * (width + 1) + (width - j.val) := by
          rw [← hA, Nat.add_mul]
          simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = rank cnf width (.grid i j) := by simp [rank]

theorem nextState_rank_lt (a : Nat → Bool) (cnf : CNF)
    (s s' : GridNode cnf (maxWidth cnf))
    (h : nextState a cnf s = some s') :
    rank cnf (maxWidth cnf) s' < rank cnf (maxWidth cnf) s := by
  cases s with
  | poison => simp [nextState] at h
  | ordinary => simp [nextState] at h
  | grid i j =>
      by_cases hi : i.val < cnf.length
      · by_cases hj : j.val < maxWidth cnf
        · cases hq : queryLiteral cnf (.grid i j) with
          | none => simp [nextState, hi, hj, hq] at h
          | some lit =>
              by_cases heq : a lit.1 == lit.2
              · simp [nextState, hi, hj, hq, heq] at h
                cases h
                exact nextOnTrue_rank_lt cnf (maxWidth cnf) i j hi
              · simp [nextState, hi, hj, hq, heq] at h
                cases h
                exact nextOnFalse_rank_lt cnf (maxWidth cnf) i j hj
        · simp [nextState, hi, hj] at h
      · simp [nextState, hi] at h

theorem gridRun_terminates (a : Nat → Bool) (cnf : CNF)
    (s : GridNode cnf (maxWidth cnf)) :
    ∃ trace dest, GridRun a cnf s trace dest := by
  induction h : rank cnf (maxWidth cnf) s using Nat.strong_induction_on generalizing s with
  | h n ih =>
      cases s with
      | poison => exact ⟨[], .poison, .stop _ (by simp [nextState])⟩
      | ordinary => exact ⟨[], .ordinary, .stop _ (by simp [nextState])⟩
      | grid i j =>
          cases hq : queryLiteral cnf (.grid i j) with
          | none => exact ⟨[], terminalNode cnf (.grid i j), .stop _ (by simp [nextState, hq])⟩
          | some lit =>
              have hb := queryLiteral_bounds cnf i j lit hq
              have hnext : nextState a cnf (.grid i j) ≠ none := by
                simp only [nextState, hb.1, hb.2, hq]
                by_cases hcond : a lit.1 == lit.2 <;> simp [hcond]
              obtain ⟨s', hs'⟩ : ∃ s', nextState a cnf (.grid i j) = some s' := by
                cases heq : nextState a cnf (.grid i j) with
                | none => exact False.elim (hnext heq)
                | some s' => exact ⟨s', rfl⟩
              have hlt := nextState_rank_lt a cnf (.grid i j) s' hs'
              have hltN : rank cnf (maxWidth cnf) s' < n := by
                rw [← h]
                exact hlt
              obtain ⟨trace, dest, hrun⟩ :=
                ih (rank cnf (maxWidth cnf) s') hltN s' rfl
              exact ⟨(lit.1, a lit.1) :: trace, dest,
                .step (.grid i j) s' lit trace dest hq hs' hrun⟩

theorem gridRun_poison_iff_cnf_satisfied
    (a : Nat → Bool) (cnf : CNF)
    (s : GridNode cnf (maxWidth cnf)) (trace : List (Nat × Bool))
    (dest : Node cnf.length (maxWidth cnf))
    (hRun : GridRun a cnf s trace dest) :
    dest = .poison ↔ cnfSatisfied a (residualNode cnf s) = true := by
  induction hRun with
  | stop s hnext =>
      cases s with
      | poison => simp [terminalNode, residualNode, cnfSatisfied]
      | ordinary => simp [terminalNode, residualNode, cnfSatisfied, clauseSatisfied]
      | grid i j =>
          by_cases hiEq : i.val = cnf.length
          · simp [terminalNode, residualNode, residualAt, hiEq, cnfSatisfied]
          · have hi : i.val < cnf.length := by
              have hle : i.val ≤ cnf.length := Nat.le_of_lt_succ i.isLt
              exact lt_of_le_of_ne hle hiEq
            have hq : queryLiteral cnf (.grid i j) = none := by
              cases hquery : queryLiteral cnf (.grid i j) with
              | none => rfl
              | some lit =>
                  have hb := queryLiteral_bounds cnf i j lit hquery
                  by_cases heq : a lit.1 == lit.2
                  · simp [nextState, hb.1, hb.2, hquery, heq] at hnext
                  · simp [nextState, hb.1, hb.2, hquery, heq] at hnext
            obtain ⟨rest, hempty⟩ :=
              residualAt_emptyClause_of_no_query cnf i j hi hq
            simp [terminalNode, residualNode, hiEq, hempty,
              cnfSatisfied, clauseSatisfied]
  | step s s' lit trace dest hq hn hchild ih =>
      cases s with
      | poison => simp [queryLiteral] at hq
      | ordinary => simp [queryLiteral] at hq
      | grid i j =>
          obtain ⟨clause, rest, tail, hcur, hclause⟩ :=
            queryLiteral_shape cnf i j lit hq
          have hb := queryLiteral_bounds cnf i j lit hq
          have hparent : residualAt cnf i.val j.val = (lit :: tail) :: rest := by
            simp [residualAt, hcur, hclause]
          by_cases heq : a lit.1 == lit.2
          · have hs : s' = .grid (nextOnTrue cnf (maxWidth cnf) i j hb.1).1
                (nextOnTrue cnf (maxWidth cnf) i j hb.1).2 := by
              apply Option.some.inj
              simpa [nextState, hb.1, hb.2, hq, heq] using hn.symm
            have hres : residualNode cnf s' = rest := by
              rw [hs]
              simpa [residualNode] using
                nextOnTrue_tracks_residual cnf (maxWidth cnf) i j hb.1
                  clause rest hcur
            have ih' : dest = .poison ↔ cnfSatisfied a rest = true := by
              simpa [hres] using ih
            simpa [residualNode, hparent, cnfSatisfied, clauseSatisfied,
              literalSatisfied, heq] using ih'
          · have hs : s' = .grid (nextOnFalse cnf (maxWidth cnf) i j hb.2).1
                (nextOnFalse cnf (maxWidth cnf) i j hb.2).2 := by
              apply Option.some.inj
              simpa [nextState, hb.1, hb.2, hq, heq] using hn.symm
            have hres : residualNode cnf s' = tail :: rest := by
              rw [hs]
              simpa [residualNode] using
                nextOnFalse_tracks_residual cnf (maxWidth cnf) i j hb.2
                  clause rest lit tail hcur hclause
            have ih' : dest = .poison ↔ cnfSatisfied a (tail :: rest) = true := by
              simpa [hres] using ih
            simpa [residualNode, hparent, cnfSatisfied, clauseSatisfied,
              literalSatisfied, heq] using ih'

theorem initialGrid_poison_iff_cnf_satisfied (a : Nat → Bool) (cnf : CNF) :
    (∃ trace, GridRun a cnf (.grid 0 0) trace .poison) ↔
      cnfSatisfied a cnf = true := by
  have hroot : residualNode cnf (.grid 0 0) = cnf := by
    cases cnf <;> rfl
  constructor
  · rintro ⟨trace, hrun⟩
    have h := gridRun_poison_iff_cnf_satisfied a cnf (.grid 0 0) trace .poison hrun
    simpa [hroot] using h.mp rfl
  · intro hsat
    obtain ⟨trace, dest, hrun⟩ :=
      gridRun_terminates a cnf (.grid 0 0)
    have h := gridRun_poison_iff_cnf_satisfied a cnf (.grid 0 0) trace dest hrun
    have hdest : dest = .poison := h.mpr (by simpa [hroot] using hsat)
    subst dest
    exact ⟨trace, hrun⟩


end QueryDAG.FiniteGridChecker

theorem solution (cnf : QueryDAG.FiniteGridChecker.CNF)
    (a : QueryDAG.FiniteGridChecker.Assignment) :
    Fintype.card (QueryDAG.FiniteGridChecker.Node cnf.length
      (QueryDAG.FiniteGridChecker.maxWidth cnf)) =
        (cnf.length + 1) * (QueryDAG.FiniteGridChecker.maxWidth cnf + 1) + 2 ∧
    (∀ s : QueryDAG.FiniteGridChecker.GridNode cnf (QueryDAG.FiniteGridChecker.maxWidth cnf),
      ∃ trace dest, QueryDAG.FiniteGridChecker.GridRun a cnf s trace dest) ∧
    ((∃ trace, QueryDAG.FiniteGridChecker.GridRun a cnf (.grid 0 0) trace .poison) ↔
      QueryDAG.FiniteGridChecker.cnfSatisfied a cnf = true) := by
  exact ⟨QueryDAG.FiniteGridChecker.node_card _ _,
    QueryDAG.FiniteGridChecker.gridRun_terminates a cnf,
    QueryDAG.FiniteGridChecker.initialGrid_poison_iff_cnf_satisfied a cnf⟩

#print axioms solution
