-- Prove2me | solution 1 for UnaryParityLifting.Exact.Supplement.endpoint_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:53.746351+00:00
-- url     : https://prove2.me/submissions/12174464-e993-4b5b-885a-91a36696a157

import Definitions.hex_88.hex_87.Def_UnaryParityLifting_Exact_Supplement_reversible

noncomputable section
open Classical
open scoped BigOperators
open UnaryParityLifting.Exact UnaryParityLifting.Exact.Supplement
set_option autoImplicit false

private theorem zmod_two_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem ordinary_indicator {V : Type} [Fintype V]
    (C : LiftSAParity.Clause V) (x : V → Bool) :
    parityIndicator (ordinaryParity C) x = clauseIndicator C x := by
  have hlit (l : V × Bool) :
      ((∑ v, (if v = l.1 then (1 : ZMod 2) else 0) * fieldBit (x v)) ≠ fieldBit l.2) ↔
        x l.1 ≠ l.2 := by
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    cases hx : x l.1 <;> cases hb : l.2 <;> norm_num [fieldBit, hx, hb]
  have h : (∀ e ∈ ordinaryParity C, (∑ v, e.coefficients v * fieldBit (x v)) ≠ e.rhs) ↔
      LiftSAParity.Falsifies x C := by
    simp only [ordinaryParity, List.forall_mem_map, Finset.mem_toList,
      LiftSAParity.Falsifies, hlit]
  simp only [parityIndicator, clauseIndicator, h]

private noncomputable def valuation {V : Type} [Fintype V]
    (x : V → Bool) : Multiset (ParityClause V) →+ ℝ where
  toFun L := (L.map (fun D => parityIndicator D x)).sum
  map_zero' := by simp
  map_add' L M := by simp

private theorem rule_valuation {V : Type} [Fintype V]
    (r : RevRule V) (hr : r.Valid) (x : V → Bool) :
    valuation x r.left = valuation x r.right := by
  change (r.left.map (fun D => parityIndicator D x)).sum =
    (r.right.map (fun D => parityIndicator D x)).sum
  cases r with
  | middle a =>
      rcases zmod_two_cases (∑ v, a v * fieldBit (x v)) with h | h <;>
        simp [RevRule.left, RevRule.right, parityIndicator,
          List.forall_mem_cons, List.forall_mem_singleton, h]
  | cut A a =>
      rcases zmod_two_cases (∑ v, a v * fieldBit (x v)) with h | h <;>
        simp only [RevRule.left, RevRule.right, Multiset.insert_eq_cons, Multiset.map_cons,
          Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton,
          parityIndicator, List.forall_mem_append, List.forall_mem_singleton] <;>
        simp [h]
  | equiv A B =>
      simpa only [RevRule.left, RevRule.right, Multiset.map_singleton,
        Multiset.sum_singleton] using hr x

private theorem move_valuation {V : Type} [Fintype V]
    (s : RevMove V) (hs : s.rule.Valid) (x : V → Bool) :
    valuation x s.input = valuation x s.output := by
  have hr := rule_valuation s.rule hs x
  cases hb : s.backwards <;>
    simp [RevMove.input, RevMove.output, hb, map_add, hr]

private theorem proof_valuation {V : Type} [Fintype V]
    (p : RevProof V) (hp : p.Valid) (x : V → Bool) :
    valuation x p.initial = valuation x p.final := by
  let states := p.initial :: p.moves.map RevMove.output
  have hstates : ∀ n (hn : n < states.length),
      valuation x (states[n]) = valuation x p.initial := by
    intro n
    induction n with
    | zero => intro hn; rfl
    | succ n ih =>
      intro hn
      have hnmove : n < p.moves.length := by simpa [states] using hn
      have hnstates : n < states.length := by simp only [states, List.length_cons, List.length_map]; omega
      have hmem : p.moves[n] ∈ p.moves := List.getElem_mem hnmove
      calc
        valuation x (states[n+1]) = valuation x (p.moves[n]).output := by simp [states]
        _ = valuation x (p.moves[n]).input := (move_valuation _ (hp.1 _ hmem) x).symm
        _ = valuation x (states[n]) := congrArg (valuation x) (hp.2 n hnmove)
        _ = valuation x p.initial := ih hnstates
  have hne : states ≠ [] := by simp [states]
  have hfinal : p.final = states.getLast hne := by
    apply Option.some.inj
    calc
      some p.final = states.getLast? := by simp [states, RevProof.final, List.getLast?_cons]
      _ = some (states.getLast hne) := List.getLast?_eq_some_getLast hne
  rw [hfinal, List.getLast_eq_getElem]
  exact (hstates (states.length - 1) (by
    have hpos : 0 < states.length := List.length_pos_iff.mpr hne
    omega)).symm

theorem solution {V : Type} [Fintype V] (F : LiftSAParity.CNF V)
    (hF : SourceCNF F) (α : {C // C ∈ F} → ℕ) (p : RevProof V) (q : ℕ) (B : Multiset (ParityClause V))
    (hp : p.Valid) (hq : 1 ≤ q)
    (hi : p.initial = ∑ C : {C // C ∈ F}, Multiset.replicate (α C) (ordinaryParity C.val))
    (hf : p.final = Multiset.replicate q [] + B) :
    ∀ x : V → Bool,
      (∑ C : {C // C ∈ F}, (α C : ℝ) * clauseIndicator C.val x) =
        (q : ℝ) + (B.map (fun D => parityIndicator D x)).sum := by
  intro x
  have hinit : valuation x p.initial =
      ∑ C : {C // C ∈ F}, (α C : ℝ) * clauseIndicator C.val x := by
    rw [hi, map_sum]
    apply Finset.sum_congr rfl
    intro C hC
    change ((Multiset.replicate (α C) (ordinaryParity C.val)).map
      (fun D => parityIndicator D x)).sum = (α C : ℝ) * clauseIndicator C.val x
    simp only [Multiset.map_replicate, Multiset.sum_replicate,
      nsmul_eq_mul, ordinary_indicator]
  calc
    (∑ C : {C // C ∈ F}, (α C : ℝ) * clauseIndicator C.val x) = valuation x p.initial := hinit.symm
    _ = valuation x p.final := proof_valuation p hp x
    _ = (q : ℝ) + (B.map (fun D => parityIndicator D x)).sum := by
      rw [hf, map_add]
      change ((Multiset.replicate q ([] : ParityClause V)).map
        (fun D => parityIndicator D x)).sum + (B.map (fun D => parityIndicator D x)).sum =
          (q : ℝ) + (B.map (fun D => parityIndicator D x)).sum
      simp [parityIndicator, nsmul_eq_mul]
