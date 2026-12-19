-- Prove2me | solution 1 for P06_TwoSatSimpleConflictPaths
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T18:52:04.263791+00:00
-- url     : https://prove2.me/submissions/071491a3-a00b-46a6-8d70-819a119e406e

import Definitions.hex_8f.hex_d9.Def_P06_TwoSatSimplePathsModel
import Theorems.hex_5a.hex_fa.Thm_P06_TwoSatPathFirstFailureIPS
import Theorems.hex_16.hex_ad.Thm_P06_ClausePathRealization
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases

noncomputable section
open BalancedImplicationsLinearMass

namespace TwoSatIndexedBridge
private theorem clause_edge {n : ℕ} {F : TwoSatImplicationPaths.Formula n}
    {s t : TwoSatImplicationPaths.Literal n} (h : TwoSatImplicationPaths.ImpEdge F s t) :
    ClauseImplication (indexedFormula F) s t := by
  obtain ⟨c, hc, hcase⟩ := h
  obtain ⟨i, hi⟩ := List.get_of_mem hc
  refine ⟨i, ?_⟩
  have hci : indexedFormula F i = c := hi
  rw [hci]
  simpa [TwoSatImplicationPaths.opposite, oppositeLiteral] using hcase

/-- Every inductive clause walk admits an indexed representation with the
same endpoints and the same actual clause-induced edges. -/
theorem index_walk {n : ℕ} {F : TwoSatImplicationPaths.Formula n}
    {s t : TwoSatImplicationPaths.Literal n}
    (p : TwoSatImplicationPaths.FailureWalk (F := F) s t) :
    ∃ L : ℕ, ∃ vertex : Fin (L + 1) → Literal n,
      vertex 0 = s ∧ vertex (Fin.last L) = t ∧
      P06ClausePathRealization.PathUsesClauseImplications (indexedFormula F) vertex := by
  induction p with
  | @edge s t h =>
      let vertex : Fin 2 → Literal n := Fin.cons s (fun _ => t)
      refine ⟨1, vertex, ?_, ?_, ?_⟩
      · simp [vertex]
      · simp [vertex]
      · intro i
        fin_cases i
        simpa [vertex] using clause_edge h
  | @cons s t u h rest ih =>
      obtain ⟨L, v, hv0, hvlast, hedges⟩ := ih
      let vertex : Fin ((L + 1) + 1) → Literal n := Fin.cons s v
      refine ⟨L + 1, vertex, ?_, ?_, ?_⟩
      · simp [vertex]
      · simpa [vertex] using hvlast
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [vertex, hv0] using clause_edge h
        · simpa [vertex] using hedges j


end TwoSatIndexedBridge

universe u

namespace DirectedWalk

/-- Delete the section between equal vertices of a directed indexed walk. -/
theorem splice {α : Type u} {R : α → α → Prop} {k : ℕ}
    (w : Fin (k + 1) → α) (a b : Fin (k + 1))
    (hlt : a.val < b.val) (heq : w a = w b)
    (hedges : ∀ i : Fin k, R (w (Fin.castSucc i)) (w i.succ)) :
    ∃ j : ℕ, j < k ∧ ∃ v : Fin (j + 1) → α,
      v 0 = w 0 ∧ v (Fin.last j) = w (Fin.last k) ∧
      ∀ i : Fin j, R (v (Fin.castSucc i)) (v i.succ) := by
  let d := b.val - a.val
  let j := k - d
  have hd : 0 < d := by dsimp [d]; omega
  have hdif : a.val + d = b.val := by dsimp [d]; omega
  have hb : b.val ≤ k := by have := b.isLt; omega
  have hj : j + d = k := by dsimp [j]; omega
  have hja : a.val ≤ j := by omega
  let v : Fin (j + 1) → α := fun i =>
    if h : i.val < a.val then w ⟨i.val, by omega⟩
    else w ⟨i.val + d, by omega⟩
  refine ⟨j, by omega, v, ?_, ?_, ?_⟩
  · by_cases ha0 : a.val = 0
    · have ha : a = 0 := Fin.ext ha0
      have hdb : (⟨d, by omega⟩ : Fin (k + 1)) = b := by
        apply Fin.ext
        simp only [Fin.val_mk]
        omega
      simp only [v, Fin.val_zero, ha0, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add]
      rw [hdb, ← ha]
      exact heq.symm
    · have ha : 0 < a.val := by omega
      simp [v, ha]
  · have hlast : ¬ j < a.val := by omega
    simp only [v, Fin.val_last, hlast, ↓reduceDIte]
    congr 1
    apply Fin.ext
    simp only [Fin.val_mk, Fin.val_last]
    omega
  · intro i
    by_cases hbefore : i.val + 1 < a.val
    · have hbefore' : i.val < a.val := by omega
      have e := hedges ⟨i.val, by omega⟩
      simpa [v, hbefore, hbefore', Fin.val_castSucc, Fin.val_succ] using e
    · by_cases hcross : i.val < a.val
      · have hc : i.val + 1 = a.val := by omega
        have hidx : (⟨i.val + 1 + d, by omega⟩ : Fin (k + 1)) = b := by
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
        have hia : (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = a := by
          apply Fin.ext
          simp only [Fin.val_mk]
          omega
        have e := hedges ⟨i.val, by omega⟩
        have e' : R (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩) := e
        have hvalue : w (⟨i.val + 1, by omega⟩ : Fin (k + 1)) = w a := congrArg w hia
        rw [hvalue] at e'
        simp only [v, Fin.val_castSucc, Fin.val_succ, hcross, hbefore, ↓reduceDIte]
        rw [hidx, ← heq]
        exact e'
      · have e := hedges ⟨i.val + d, by omega⟩
        simpa [v, hcross, hbefore, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc,
          Nat.add_comm, Nat.add_left_comm] using e

/-- Every finite directed walk has an endpoint-preserving simple subwalk no
longer than the original, even when the endpoints are equal. -/
theorem loopErase {α : Type u} (R : α → α → Prop) {n : ℕ}
    (v : Fin (n + 1) → α)
    (hwalk : ∀ i : Fin n, R (v (Fin.castSucc i)) (v i.succ)) :
    ∃ k : ℕ, ∃ w : Fin (k + 1) → α,
      k ≤ n ∧ w 0 = v 0 ∧ w (Fin.last k) = v (Fin.last n) ∧
      (∀ i : Fin k, R (w (Fin.castSucc i)) (w i.succ)) ∧ Function.Injective w := by
  classical
  let ExistsWalk : ℕ → Prop := fun k =>
    ∃ w : Fin (k + 1) → α,
      w 0 = v 0 ∧ w (Fin.last k) = v (Fin.last n) ∧
      (∀ i : Fin k, R (w (Fin.castSucc i)) (w i.succ))
  have hex : ∃ k, ExistsWalk k := ⟨n, v, rfl, rfl, hwalk⟩
  let k := Nat.find hex
  have hk : ExistsWalk k := Nat.find_spec hex
  have hleast : ∀ m, ExistsWalk m → k ≤ m := fun m hm => Nat.find_min' hex hm
  obtain ⟨w, hstart, hend, hedges⟩ := hk
  refine ⟨k, w, hleast n ⟨v, rfl, rfl, hwalk⟩, hstart, hend, hedges, ?_⟩
  have hnoShorter (a b : Fin (k + 1)) (hlt : a.val < b.val)
      (heq : w a = w b) : False := by
    obtain ⟨j, hj, u, hu0, huend, huedges⟩ := splice w a b hlt heq hedges
    have hm := hleast j ⟨u, hu0.trans hstart, huend.trans hend, huedges⟩
    omega
  intro a b heq
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (hnoShorter a b hlt heq).elim
  · exact (hnoShorter b a hlt heq.symm).elim


end DirectedWalk

open TwoSatIndexedBridge
namespace TwoSatSimplePathBridge
/-- In an unsatisfiable nonempty-clause 2-CNF, two simple algebraically
realized implication paths connect a variable's two polarities. -/
theorem unsat_simple_paths {n : ℕ} (F : TwoSatImplicationPaths.Formula n)
    (hwidth : ∀ c ∈ F, c.card ≤ 2) (hne : ∀ c ∈ F, c.Nonempty)
    (hunsat : ¬ ∃ a : Fin n → Bool, TwoSatImplicationPaths.IsSatisfying F a) :
    ∃ v : Fin n, ∃ L₁ L₂ : ℕ,
      ∃ p : ImplicationPath n F.length L₁, ∃ q : ImplicationPath n F.length L₂,
        p.formula = indexedFormula F ∧ q.formula = indexedFormula F ∧
        0 < L₁ ∧ 0 < L₂ ∧
        p.vertex 0 = (v, true) ∧ p.vertex (Fin.last L₁) = (v, false) ∧
        q.vertex 0 = (v, false) ∧ q.vertex (Fin.last L₂) = (v, true) ∧
        Function.Injective p.vertex ∧ Function.Injective q.vertex ∧
        L₁ < 2 * n ∧ L₂ < 2 * n := by
  obtain ⟨v, p, q, _⟩ := P06_TwoSatPathFirstFailureIPS F hwidth hne hunsat
  obtain ⟨a, va, ha0, halast, haedges⟩ := index_walk p
  obtain ⟨b, vb, hb0, hblast, hbedges⟩ := index_walk q
  obtain ⟨L₁, v₁, _, h₁0, h₁last, h₁edges, h₁inj⟩ :=
    DirectedWalk.loopErase (ClauseImplication (indexedFormula F)) va haedges
  obtain ⟨L₂, v₂, _, h₂0, h₂last, h₂edges, h₂inj⟩ :=
    DirectedWalk.loopErase (ClauseImplication (indexedFormula F)) vb hbedges
  have h₁start : v₁ 0 = (v, true) := h₁0.trans ha0
  have h₁end : v₁ (Fin.last L₁) = (v, false) := h₁last.trans halast
  have h₂start : v₂ 0 = (v, false) := h₂0.trans hb0
  have h₂end : v₂ (Fin.last L₂) = (v, true) := h₂last.trans hblast
  have h₁pos : 0 < L₁ := by
    by_contra h
    have : L₁ = 0 := by omega
    subst L₁
    have hbad : (v, true) = (v, false) := by simpa using h₁start.symm.trans h₁end
    have hb := congrArg Prod.snd hbad
    cases hb
  have h₂pos : 0 < L₂ := by
    by_contra h
    have : L₂ = 0 := by omega
    subst L₂
    have hbad : (v, false) = (v, true) := by simpa using h₂start.symm.trans h₂end
    have hb := congrArg Prod.snd hbad
    cases hb
  have h₁bound : L₁ < 2 * n := by
    have h := Fintype.card_le_of_injective v₁ h₁inj
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at h
    omega
  have h₂bound : L₂ < 2 * n := by
    have h := Fintype.card_le_of_injective v₂ h₂inj
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at h
    omega
  obtain ⟨p', hpformula, hpvertex⟩ := (P06_ClausePathRealization (indexedFormula F)).2 L₁ v₁ h₁edges
  obtain ⟨q', hqformula, hqvertex⟩ := (P06_ClausePathRealization (indexedFormula F)).2 L₂ v₂ h₂edges
  refine ⟨v, L₁, L₂, p', q', hpformula, hqformula, h₁pos, h₂pos, ?_, ?_, ?_, ?_, ?_, ?_, h₁bound, h₂bound⟩
  · rw [hpvertex]; exact h₁start
  · rw [hpvertex]; exact h₁end
  · rw [hqvertex]; exact h₂start
  · rw [hqvertex]; exact h₂end
  · rw [hpvertex]; exact h₁inj
  · rw [hqvertex]; exact h₂inj


end TwoSatSimplePathBridge

theorem solution : P06TwoSatSimplePaths.Statement := by
  intro n F hw hn hu
  exact TwoSatSimplePathBridge.unsat_simple_paths F hw hn hu

#print axioms solution
