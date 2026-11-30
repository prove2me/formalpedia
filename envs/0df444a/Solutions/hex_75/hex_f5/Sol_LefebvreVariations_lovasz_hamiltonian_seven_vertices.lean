-- Prove2me | solution 1 for LefebvreVariations.lovasz_hamiltonian_seven_vertices
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:57:29.431047+00:00
-- url     : https://prove2.me/submissions/541086f6-09d5-4dc8-bec9-58413b854ffb

import Mathlib

/-!
Informal proof (same certificate as the 6-vertex case). An automorphism `φ` with `φ 0 = u` maps
the neighbours of `0` bijectively onto the neighbours of `u`, so `G` is regular. Encode `G` by
the 21 Booleans `b_ij = [G.Adj i j]` (`i < j`). A kernel check walks the assignments, cutting a
branch once a vertex whose row is complete has a degree different from vertex 0. At each regular
leaf it finds a Hamiltonian path `p0, …, p6`, or else a Boolean colouring of the vertices that is
constant along edges but not constant. Connectedness of `G` rules out the second case.
-/

def lhA7 (l : List Bool) (i j : Fin 7) : Bool :=
  if i.val < j.val then l.getD (i.val * (13 - i.val) / 2 + j.val - i.val - 1) false
  else if j.val < i.val then l.getD (j.val * (13 - j.val) / 2 + i.val - j.val - 1) false
  else false

def lhDg7 (x0 x1 x2 x3 x4 x5 x6 : Bool) : ℕ :=
  x0.toNat + x1.toNat + x2.toNat + x3.toNat + x4.toNat + x5.toNat + x6.toNat

abbrev lhConn7 (A : Fin 7 → Fin 7 → Bool) : Prop :=
  ∀ s0 s1 s2 s3 s4 s5 s6 : Bool,
    (∀ i j : Fin 7, A i j = true →
      ![s0, s1, s2, s3, s4, s5, s6] i = ![s0, s1, s2, s3, s4, s5, s6] j) →
    s0 = s1 ∧ s0 = s2 ∧ s0 = s3 ∧ s0 = s4 ∧ s0 = s5 ∧ s0 = s6

abbrev lhHam7 (A : Fin 7 → Fin 7 → Bool) : Prop :=
  ∃ p0 p1 : Fin 7, A p0 p1 = true ∧
    ∃ p2 : Fin 7, A p1 p2 = true ∧ p2 ≠ p0 ∧
    ∃ p3 : Fin 7, A p2 p3 = true ∧ p3 ≠ p0 ∧ p3 ≠ p1 ∧
    ∃ p4 : Fin 7, A p3 p4 = true ∧ p4 ≠ p0 ∧ p4 ≠ p1 ∧ p4 ≠ p2 ∧
    ∃ p5 : Fin 7, A p4 p5 = true ∧ p5 ≠ p0 ∧ p5 ≠ p1 ∧ p5 ≠ p2 ∧ p5 ≠ p3 ∧
    ∃ p6 : Fin 7, A p5 p6 = true ∧ p6 ≠ p0 ∧ p6 ≠ p1 ∧ p6 ≠ p2 ∧ p6 ≠ p3 ∧ p6 ≠ p4

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 2000 in
theorem lhCore7 :
    ∀ b01 b02 b03 b04 b05 b06 : Bool,
    ∀ b12 b13 b14 b15 b16 : Bool,
    lhDg7 b01 false b12 b13 b14 b15 b16 = lhDg7 false b01 b02 b03 b04 b05 b06 →
    ∀ b23 b24 b25 b26 : Bool,
    lhDg7 b02 b12 false b23 b24 b25 b26 = lhDg7 false b01 b02 b03 b04 b05 b06 →
    ∀ b34 b35 b36 : Bool,
    lhDg7 b03 b13 b23 false b34 b35 b36 = lhDg7 false b01 b02 b03 b04 b05 b06 →
    ∀ b45 b46 : Bool,
    lhDg7 b04 b14 b24 b34 false b45 b46 = lhDg7 false b01 b02 b03 b04 b05 b06 →
    ∀ b56 : Bool,
    lhDg7 b05 b15 b25 b35 b45 false b56 = lhDg7 false b01 b02 b03 b04 b05 b06 →
    lhDg7 b06 b16 b26 b36 b46 b56 false = lhDg7 false b01 b02 b03 b04 b05 b06 →
    lhHam7 (lhA7 [b01, b02, b03, b04, b05, b06, b12, b13, b14, b15, b16, b23, b24, b25, b26, b34, b35, b36, b45, b46, b56]) ∨ ¬ lhConn7 (lhA7 [b01, b02, b03, b04, b05, b06, b12, b13, b14, b15, b16, b23, b24, b25, b26, b34, b35, b36, b45, b46, b56]) := by
  decide +kernel

theorem solution (G : SimpleGraph (Fin 7)) [DecidableRel G.Adj]
    (hconn : G.Connected)
    (htrans : ∀ u v : Fin 7, ∃ φ : Fin 7 ≃ Fin 7,
      φ u = v ∧ ∀ a b : Fin 7, G.Adj a b ↔ G.Adj (φ a) (φ b)) :
    ∃ path : List (Fin 7), path.Nodup ∧
      path.length = Fintype.card (Fin 7) ∧
      List.Chain' G.Adj path := by
  let l : List Bool := [decide (G.Adj 0 1), decide (G.Adj 0 2), decide (G.Adj 0 3),
    decide (G.Adj 0 4), decide (G.Adj 0 5), decide (G.Adj 0 6), decide (G.Adj 1 2),
    decide (G.Adj 1 3), decide (G.Adj 1 4), decide (G.Adj 1 5), decide (G.Adj 1 6),
    decide (G.Adj 2 3), decide (G.Adj 2 4), decide (G.Adj 2 5), decide (G.Adj 2 6),
    decide (G.Adj 3 4), decide (G.Adj 3 5), decide (G.Adj 3 6), decide (G.Adj 4 5),
    decide (G.Adj 4 6), decide (G.Adj 5 6)]
  have hB : ∀ i j : Fin 7, lhA7 l i j = decide (G.Adj i j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [lhA7, l] <;> exact G.adj_comm _ _
  have hdeg : ∀ i : Fin 7, lhDg7 (lhA7 l i 0) (lhA7 l i 1) (lhA7 l i 2) (lhA7 l i 3)
      (lhA7 l i 4) (lhA7 l i 5) (lhA7 l i 6) = (Finset.univ.filter (G.Adj i)).card := by
    intro i
    rw [Finset.card_filter, Fin.sum_univ_seven]
    simp only [hB, lhDg7, Bool.toNat, Bool.cond_decide]
  have hreg : ∀ u : Fin 7, (Finset.univ.filter (G.Adj u)).card =
      (Finset.univ.filter (G.Adj 0)).card := by
    intro u
    obtain ⟨φ, hφu, hφ⟩ := htrans 0 u
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    subst hφu
    exact (Fintype.card_congr (φ.subtypeEquiv (fun a => hφ 0 a))).symm
  have key : ∀ i : Fin 7, lhDg7 (lhA7 l i 0) (lhA7 l i 1) (lhA7 l i 2) (lhA7 l i 3)
      (lhA7 l i 4) (lhA7 l i 5) (lhA7 l i 6) = lhDg7 (lhA7 l 0 0) (lhA7 l 0 1) (lhA7 l 0 2)
      (lhA7 l 0 3) (lhA7 l 0 4) (lhA7 l 0 5) (lhA7 l 0 6) := by
    intro i; rw [hdeg, hdeg, hreg]
  have hc : lhConn7 (lhA7 l) := by
    intro s0 s1 s2 s3 s4 s5 s6 hs
    let s : Fin 7 → Bool := ![s0, s1, s2, s3, s4, s5, s6]
    have hwalk : ∀ u v : Fin 7, G.Reachable u v → s u = s v := by
      intro u v ⟨p⟩
      induction p with
      | nil => rfl
      | cons h _ ih => exact (hs _ _ (by rw [hB]; exact decide_eq_true h)).trans ih
    exact ⟨hwalk 0 1 (hconn 0 1), hwalk 0 2 (hconn 0 2), hwalk 0 3 (hconn 0 3),
      hwalk 0 4 (hconn 0 4), hwalk 0 5 (hconn 0 5), hwalk 0 6 (hconn 0 6)⟩
  have hcore : lhHam7 (lhA7 l) ∨ ¬ lhConn7 (lhA7 l) :=
    lhCore7 (decide (G.Adj 0 1)) (decide (G.Adj 0 2)) (decide (G.Adj 0 3)) (decide (G.Adj 0 4))
      (decide (G.Adj 0 5)) (decide (G.Adj 0 6)) (decide (G.Adj 1 2)) (decide (G.Adj 1 3))
      (decide (G.Adj 1 4)) (decide (G.Adj 1 5)) (decide (G.Adj 1 6)) (key 1)
      (decide (G.Adj 2 3)) (decide (G.Adj 2 4)) (decide (G.Adj 2 5)) (decide (G.Adj 2 6)) (key 2)
      (decide (G.Adj 3 4)) (decide (G.Adj 3 5)) (decide (G.Adj 3 6)) (key 3)
      (decide (G.Adj 4 5)) (decide (G.Adj 4 6)) (key 4) (decide (G.Adj 5 6)) (key 5) (key 6)
  obtain ⟨p0, p1, h01, p2, h12, h20, p3, h23, h30, h31, p4, h34, h40, h41, h42,
    p5, h45, h50, h51, h52, h53, p6, h56, h60, h61, h62, h63, h64⟩ :=
    hcore.resolve_right (not_not.mpr hc)
  rw [hB] at h01 h12 h23 h34 h45 h56
  have a01 := of_decide_eq_true h01
  have a12 := of_decide_eq_true h12
  have a23 := of_decide_eq_true h23
  have a34 := of_decide_eq_true h34
  have a45 := of_decide_eq_true h45
  have a56 := of_decide_eq_true h56
  refine ⟨[p0, p1, p2, p3, p4, p5, p6], ?_, by simp, ?_⟩
  · have n01 := G.ne_of_adj a01
    have n12 := G.ne_of_adj a12
    have n23 := G.ne_of_adj a23
    have n34 := G.ne_of_adj a34
    have n45 := G.ne_of_adj a45
    have n56 := G.ne_of_adj a56
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      and_true, not_or]
    refine ⟨⟨n01, Ne.symm h20, Ne.symm h30, Ne.symm h40, Ne.symm h50, Ne.symm h60⟩,
      ⟨n12, Ne.symm h31, Ne.symm h41, Ne.symm h51, Ne.symm h61⟩,
      ⟨n23, Ne.symm h42, Ne.symm h52, Ne.symm h62⟩, ⟨n34, Ne.symm h53, Ne.symm h63⟩,
      ⟨n45, Ne.symm h64⟩, n56, not_false⟩
  · exact .cons_cons a01 (.cons_cons a12 (.cons_cons a23 (.cons_cons a34
      (.cons_cons a45 (.cons_cons a56 (.singleton _))))))
