-- Prove2me | solution 1 for CountingLinExt33.deadline_constraints
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T09:34:14.314569+00:00
-- url     : https://prove2.me/submissions/bd7cc44a-528f-4398-a97c-1be311874b46

import Mathlib
import Definitions.hex_1a.hex_5f.Def_FCP_LinearExtensions
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33 CountingLinExt33.Main

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    (hB : Antichain P B) (g : Fin n → Option (Fin n)) (hg : Compatible P B g) :
    Antichain (patternOrder P B g hg) B ∧
    ∀ v ∈ B,
      predecessors (patternOrder P B g hg) B v = predecessors P B v ∧
      (g v = none → successors (patternOrder P B g hg) B v = ∅) ∧
      ∀ y, g v = some y →
        (patternOrder P B g hg).lt v y ∧
        (∀ z ∈ successors P B v, z ≠ y → (patternOrder P B g hg).lt y z) ∧
        ∀ x, x ∈ successors (patternOrder P B g hg) B v ↔
          x ∈ core B ∧ (patternOrder P B g hg).le y x := by
  classical
  let Q := patternOrder P B g hg
  let A := augmented P B g
  have ltQ {x y : Fin n} : Q.lt x y ↔ Relation.TransGen A x y := by
    change ((x = y ∨ Relation.TransGen A x y) ∧ ¬ (y = x ∨ Relation.TransGen A y x)) ↔ _
    constructor
    · rintro ⟨he | hp, hn⟩
      · exact False.elim (hn (Or.inl he.symm))
      · exact hp
    · intro hp
      refine ⟨Or.inr hp, ?_⟩
      rintro (he | hback)
      · exact hg.2 x (he ▸ hp)
      · exact hg.2 x (hp.trans hback)
  have pass {x y : Fin n} (h : A x y) : Q.le x y := Or.inr (Relation.TransGen.single h)
  have pred {v x : Fin n} (O : PartialOrder (Fin n)) :
      x ∈ predecessors O B v ↔ x ∈ core B ∧ O.lt x v := by
    rw [predecessors, Finset.mem_filter]
  have succ {v x : Fin n} (O : PartialOrder (Fin n)) :
      x ∈ successors O B v ↔ x ∈ core B ∧ O.lt v x := by
    rw [successors, Finset.mem_filter]
  have deadline {v y : Fin n} (he : g v = some y) : y ∈ successors P B v := by
    have both : v ∈ B ∧ (successors P B v).Nonempty := by
      by_contra hn
      have hnone := (hg.1 v).2 (not_and_or.mp hn)
      rw [he] at hnone
      contradiction
    obtain ⟨w, hw, hew⟩ := (hg.1 v).1 both
    rw [he] at hew
    exact (Option.some.inj hew).symm ▸ hw
  have lastEdge {x y : Fin n} (h : A x y)
      (hy : ∃ b ∈ B, P.le y b) : P.lt x y := by
    rcases h with h | ⟨w, hw, _, hys, _⟩
    · exact h
    · obtain ⟨b, hb, hyb⟩ := hy
      exact False.elim (hB w hw b hb
        (@lt_of_lt_of_le _ P.toPreorder w y b ((succ P).mp hys).2 hyb))
  have back {x y : Fin n} (path : Relation.TransGen A x y) :
      (∃ b ∈ B, P.le y b) → P.lt x y := by
    induction path with
    | single h => exact lastEdge h
    | @tail z y _ hz ih =>
      intro hbelow
      have hzy := lastEdge hz hbelow
      obtain ⟨b, hb, hyb⟩ := hbelow
      have hzb := P.le_trans z y b (@le_of_lt _ P.toPreorder z y hzy) hyb
      exact @lt_trans _ P.toPreorder x z y (ih ⟨b,hb,hzb⟩) hzy
  have toB {x v : Fin n} (hv : v ∈ B) : Q.lt x v ↔ P.lt x v := by
    constructor
    · intro hxv
      exact back (ltQ.mp hxv) ⟨v, hv, P.le_refl v⟩
    · intro hxv
      exact ltQ.mpr (Relation.TransGen.single (Or.inl hxv))
  have firstEdge {v z : Fin n} (hv : v ∈ B) (h : A v z) : z ∈ successors P B v := by
    rcases h with h | ⟨_, _, hd, _, _⟩
    · have hz : z ∉ B := fun hz => hB v hv z hz h
      exact (succ P).mpr ⟨by simp [core, hz], h⟩
    · have hv' : v ∈ core B := (succ P).mp (deadline hd) |>.1
      exact False.elim ((Finset.mem_sdiff.mp hv').2 hv)
  have first (v : Fin n) (hv : v ∈ B) {x : Fin n} (path : Relation.TransGen A v x) :
      ∃ z ∈ successors P B v, Q.le z x := by
    induction path with
    | @single x h => exact ⟨x, firstEdge hv h, Q.le_refl x⟩
    | @tail z x _ hzx ih =>
      obtain ⟨w, hw, hwz⟩ := ih
      exact ⟨w, hw, Q.le_trans w z x hwz (pass hzx)⟩
  change Antichain Q B ∧ _
  refine ⟨fun u hu v hv h => hB u hu v hv ((toB hv).mp h), ?_⟩
  intro v hv
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [pred, toB hv]
  · intro he
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨z, hz, _⟩ := first v hv (ltQ.mp ((succ Q).mp hx).2)
    obtain ⟨w, _, hw⟩ := (hg.1 v).1 ⟨hv, ⟨z, hz⟩⟩
    rw [he] at hw
    contradiction
  · intro y he
    have hyv : P.lt v y := ((succ P).mp (deadline he)).2
    have hvy : Q.lt v y := ltQ.mpr (Relation.TransGen.single (Or.inl hyv))
    have yBefore : ∀ z ∈ successors P B v, z ≠ y → Q.lt y z := by
      intro z hz hn
      exact ltQ.mpr (Relation.TransGen.single (Or.inr ⟨v, hv, he, hz, Ne.symm hn⟩))
    refine ⟨hvy, yBefore, ?_⟩
    intro x
    rw [succ]
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨z, hz, hzX⟩ := first v hv (ltQ.mp h)
      have hyz : Q.le y z := by
        by_cases heq : z = y
        · subst z
          exact Q.le_refl y
        · exact @le_of_lt _ Q.toPreorder y z (yBefore z hz heq)
      exact ⟨hx, Q.le_trans y z x hyz hzX⟩
    · rintro ⟨hx, hyx⟩
      exact ⟨hx, @lt_of_lt_of_le _ Q.toPreorder v y x hvy hyx⟩
