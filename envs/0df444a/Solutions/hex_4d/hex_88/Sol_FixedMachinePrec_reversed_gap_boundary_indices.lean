-- Prove2me | solution 1 for FixedMachinePrec.reversed_gap_boundary_indices
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T17:37:12.735483+00:00
-- url     : https://prove2.me/submissions/50b58e5f-74a7-490e-8cc5-2bfd9990b6a4

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator



open FixedMachinePrec

private theorem chain_on_boundaries {α} {R : α → α → Prop} {l : List α} (hl : l.IsChain R) {a b} (hab : (a,b) ∈ l.zip l.tail) : R a b := by
  cases l with
  | nil => simp at hab
  | cons z zs =>
    induction zs generalizing z with
    | nil => simp at hab
    | cons w ws ih =>
      rcases List.mem_cons.mp hab with eq | h
      · cases eq;exact (List.isChain_cons_cons.mp hl).1
      · exact ih _ (List.isChain_cons_cons.mp hl).2 h


set_option maxHeartbeats 1600000 in
theorem solution {N : ℕ} (S : List (Finset (Fin N))) (center n v : ℕ) (hc : 1 ≤ center) (hv : center+v=n+1)
    (hs : S.length=n) (marks : List ℕ) (last : ℕ) (order : (0::marks).Pairwise (· < ·))
    (range : ∀ t ∈ marks, 0<t ∧ t<v) (ending : (0::marks).getLast? = some last)
    (R : ℕ → ℕ → Prop) (walk : (0::marks).IsChain R) (term : R last v) (vpos : 0<v) :
    let g := fun q : ℕ => n+1-q
    let actual := center :: marks.reverse.map g
    ∀ A ∈ gaps S actual, A ≠ slotsBetween S 0 center →
      ∃ p q, p<q ∧ q≤v ∧ R p q ∧ (p=0 ∨ p∈marks) ∧ (q=v ∨ q∈marks) ∧ A = slotsBetween S (g q) (g p) := by
  let g (q : ℕ) := n+1-q
  let l := (0::marks) ++ [v]
  let link (a b : ℕ) := a<b ∧ b≤v ∧ R a b ∧ (a=0 ∨ a∈marks) ∧ (b=v ∨ b∈marks)
  have within (x) (hx : x∈0::marks) : x<v := (List.mem_cons.mp hx).elim (fun e => e ▸ vpos) (fun h => (range x h).2)
  have chain : l.IsChain link := by
    apply List.isChain_append.mpr
    refine ⟨?_,by simp,?_⟩
    · apply List.isChain_iff_getElem.mpr
      intro i h;let l₀ := 0::marks
      have first : i<l₀.length := by change i<(0::marks).length;omega
      have lt := List.pairwise_iff_getElem.mp order i (i+1) first h (by omega)
      refine ⟨lt,(within _ (List.getElem_mem h)).le,List.isChain_iff_getElem.mp walk i h,List.mem_cons.mp (List.getElem_mem first),?_⟩
      exact Or.inr (by simpa using List.getElem_mem (l := marks) (i := i) (by simpa using h))
    · intro a ha b hb
      have eq : last=a := by simpa [ending] using ha
      obtain rfl : b=v := by simpa using hb.symm
      subst a
      have lm : last∈0::marks := List.mem_of_mem_getLast? (by simp [ending])
      exact ⟨within _ lm,le_rfl,term,List.mem_cons.mp lm,Or.inl rfl⟩
  let back (i j : ℕ) := ∃ a b, link a b ∧ i=g b ∧ j=g a
  have rev : (l.reverse.map g).IsChain back := by
    apply (List.isChain_map g).mpr;apply List.isChain_reverse.mpr
    exact chain.imp fun a b h => ⟨a,b,h,rfl,rfl⟩
  have eq : l.reverse.map g = center :: marks.reverse.map g ++ [n+1] := by simp [l,g,show n+1-v=center by omega]
  rw [eq] at rev
  let steps i j := (i=0 ∧ j=center) ∨ back i j
  have all : (0::center::marks.reverse.map g ++ [n+1]).IsChain steps := List.isChain_cons_cons.mpr ⟨Or.inl ⟨rfl,rfl⟩,rev.imp (fun _ _ h => Or.inr h)⟩
  dsimp only
  intro A ha hnot
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := List.mem_map.mp ha
  rw [hs] at hij
  rcases chain_on_boundaries all hij with ⟨rfl,rfl⟩|⟨p,q,edge,rfl,rfl⟩
  · exact (hnot rfl).elim
  · exact ⟨p,q,edge.1,edge.2.1,edge.2.2.1,edge.2.2.2.1,edge.2.2.2.2,rfl⟩
