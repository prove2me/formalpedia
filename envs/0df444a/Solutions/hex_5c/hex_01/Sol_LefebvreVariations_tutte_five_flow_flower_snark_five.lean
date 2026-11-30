-- Prove2me | solution 1 for LefebvreVariations.tutte_five_flow_flower_snark_five
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:48:12.473924+00:00
-- url     : https://prove2.me/submissions/8e89323c-f11d-41b7-ad37-f214cb47a2cc

import Mathlib

namespace FlowerSnarkFlow

/-- The adjacency relation from the statement's hypothesis `hG`. -/
def P : SimpleGraph (Fin 20) where
  Adj a b := ((a.val < 5 ∧ (b.val = a.val + 5 ∨ b.val = a.val + 10 ∨ b.val = a.val + 15)) ∨
       (b.val < 5 ∧ (a.val = b.val + 5 ∨ a.val = b.val + 10 ∨ a.val = b.val + 15)) ∨
       (5 ≤ a.val ∧ a.val < 10 ∧ 5 ≤ b.val ∧ b.val < 10 ∧
         (b.val - 5 = (a.val - 5 + 1) % 5 ∨ a.val - 5 = (b.val - 5 + 1) % 5)) ∨
       (10 ≤ a.val ∧ a.val < 15 ∧ 10 ≤ b.val ∧ b.val < 15 ∧
         ((b.val - 10 = a.val - 10 + 1 ∨ a.val - 10 = b.val - 10 + 1))) ∨
       (15 ≤ a.val ∧ a.val < 20 ∧ 15 ≤ b.val ∧ b.val < 20 ∧
         ((b.val - 15 = a.val - 15 + 1 ∨ a.val - 15 = b.val - 15 + 1))) ∨
       (a.val = 14 ∧ b.val = 15) ∨ (b.val = 14 ∧ a.val = 15) ∨
       (a.val = 19 ∧ b.val = 10) ∨ (b.val = 19 ∧ a.val = 10))
  symm := ⟨fun a b h => by
    rcases h with h | h | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ |
      h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl ⟨h3, h4, h1, h2, h5.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h1, h2, h5.symm⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h4, h1, h2, h5.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))⟩
  loopless := ⟨fun a h => by
    rcases h with h | h | h | h | h | h | h | h | h <;> omega⟩

instance decP : DecidableRel P.Adj := fun a b => by unfold P; infer_instance

/-- Flow values on the edges `(a, b)` with `a < b`, directed from `a` to `b`. -/
def table : List ((ℕ × ℕ) × ℕ) :=
  [((0, 5), 4), ((0, 10), 3), ((0, 15), 3), ((1, 6), 2), ((1, 11), 2), ((1, 16), 1),
   ((2, 7), 4), ((2, 12), 2), ((2, 17), 4), ((3, 8), 1), ((3, 13), 3), ((3, 18), 1),
   ((4, 9), 4), ((4, 14), 4), ((4, 19), 2), ((5, 6), 2), ((5, 9), 2), ((6, 7), 4),
   ((7, 8), 3), ((8, 9), 4), ((10, 11), 2), ((10, 19), 1), ((11, 12), 4), ((12, 13), 1),
   ((13, 14), 4), ((14, 15), 3), ((15, 16), 1), ((16, 17), 2), ((17, 18), 1), ((18, 19), 2)]

def g (a b : ℕ) : ZMod 5 := ((table.lookup (a, b)).getD 0 : ℕ)

/-- The flow from `a` to `b`; antisymmetric. -/
def f (a b : Fin 20) : ZMod 5 := if a.val < b.val then g a.val b.val else -g b.val a.val

/-- Contribution of the edge `s(a, b)` to inflow minus outflow at `v`. -/
def h (v a b : Fin 20) : ZMod 5 := (if b = v then f a b else 0) - (if a = v then f a b else 0)

lemma h_symm : ∀ v a b : Fin 20, h v a b = h v b a := by decide +kernel

def H (v : Fin 20) : Sym2 (Fin 20) → ZMod 5 :=
  Sym2.lift ⟨h v, fun a b => h_symm v a b⟩

lemma f_ne : ∀ a b : Fin 20, P.Adj a b → f a b ≠ 0 := by decide +kernel

lemma conservation : ∀ v : Fin 20, ∑ e : P.edgeSet, H v e.val = 0 := by decide +kernel

end FlowerSnarkFlow

open FlowerSnarkFlow in
theorem solution (G : SimpleGraph (Fin 20)) [DecidableRel G.Adj]
    (hG : ∀ a b : Fin 20, G.Adj a b ↔
      ((a.val < 5 ∧ (b.val = a.val + 5 ∨ b.val = a.val + 10 ∨ b.val = a.val + 15)) ∨
       (b.val < 5 ∧ (a.val = b.val + 5 ∨ a.val = b.val + 10 ∨ a.val = b.val + 15)) ∨
       (5 ≤ a.val ∧ a.val < 10 ∧ 5 ≤ b.val ∧ b.val < 10 ∧
         (b.val - 5 = (a.val - 5 + 1) % 5 ∨ a.val - 5 = (b.val - 5 + 1) % 5)) ∨
       (10 ≤ a.val ∧ a.val < 15 ∧ 10 ≤ b.val ∧ b.val < 15 ∧
         ((b.val - 10 = a.val - 10 + 1 ∨ a.val - 10 = b.val - 10 + 1))) ∨
       (15 ≤ a.val ∧ a.val < 20 ∧ 15 ≤ b.val ∧ b.val < 20 ∧
         ((b.val - 15 = a.val - 15 + 1 ∨ a.val - 15 = b.val - 15 + 1))) ∨
       (a.val = 14 ∧ b.val = 15) ∨ (b.val = 14 ∧ a.val = 15) ∨
       (a.val = 19 ∧ b.val = 10) ∨ (b.val = 19 ∧ a.val = 10))) :
    ∃ (orient : G.edgeSet → Bool) (flow : G.edgeSet → ZMod 5),
      (∀ e, flow e ≠ 0) ∧
      ∀ v : Fin 20,
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.2 = v then flow e
          else if orient e = false ∧ e.val.out.1 = v then flow e else 0) =
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.1 = v then flow e
          else if orient e = false ∧ e.val.out.2 = v then flow e else 0) := by
  have hGP : G = P := by ext a b; exact hG a b
  subst hGP
  have hinst : ‹DecidableRel P.Adj› = decP := Subsingleton.elim _ _
  subst hinst
  have hout : ∀ z : Sym2 (Fin 20), s(z.out.1, z.out.2) = z := fun z => z.out_eq
  refine ⟨fun _ => true, fun e => f e.val.out.1 e.val.out.2, ?_, ?_⟩
  · intro e
    apply f_ne
    rw [← SimpleGraph.mem_edgeSet, hout]
    exact e.prop
  · intro v
    simp only [true_and, Bool.true_eq_false, false_and, if_false]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    have key : ∀ e : P.edgeSet,
        ((if e.val.out.2 = v then f e.val.out.1 e.val.out.2 else 0) -
          if e.val.out.1 = v then f e.val.out.1 e.val.out.2 else 0) = H v e.val := by
      intro e
      conv_rhs => rw [← hout e.val]
      rfl
    simp_rw [key]
    exact conservation v
