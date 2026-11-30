-- Prove2me | solution 1 for LefebvreVariations.tutte_five_flow_petersen
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:20:31.492245+00:00
-- url     : https://prove2.me/submissions/065eebba-3f46-4cf6-b346-892f0ace660f

import Mathlib

namespace PetersenFlow

/-- The adjacency relation from the statement's hypothesis `hG`. -/
def P : SimpleGraph (Fin 10) where
  Adj a b := (a.val < 5 ∧ b.val < 5 ∧ (b.val = (a.val + 1) % 5 ∨ a.val = (b.val + 1) % 5)) ∨
       (5 ≤ a.val ∧ 5 ≤ b.val ∧
         ((b.val - 5) = ((a.val - 5) + 2) % 5 ∨ (a.val - 5) = ((b.val - 5) + 2) % 5)) ∨
       (a.val < 5 ∧ b.val = a.val + 5) ∨ (b.val < 5 ∧ a.val = b.val + 5)
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance decP : DecidableRel P.Adj := fun a b => by unfold P; infer_instance

/-- Flow values on the edges `(a, b)` with `a < b`, directed from `a` to `b`. -/
def table : List ((ℕ × ℕ) × ℕ) :=
  [((0, 1), 1), ((0, 4), 1), ((0, 5), 3), ((1, 2), 2), ((1, 6), 4), ((2, 3), 1), ((2, 7), 1),
   ((3, 4), 3), ((3, 8), 3), ((4, 9), 4), ((5, 7), 2), ((5, 8), 1), ((6, 8), 1), ((6, 9), 3),
   ((7, 9), 3)]

def g (a b : ℕ) : ZMod 5 := ((table.lookup (a, b)).getD 0 : ℕ)

/-- The flow from `a` to `b`; antisymmetric. -/
def f (a b : Fin 10) : ZMod 5 := if a.val < b.val then g a.val b.val else -g b.val a.val

/-- Contribution of the edge `s(a, b)` to inflow minus outflow at `v`. -/
def h (v a b : Fin 10) : ZMod 5 := (if b = v then f a b else 0) - (if a = v then f a b else 0)

lemma h_symm : ∀ v a b : Fin 10, h v a b = h v b a := by decide +kernel

def H (v : Fin 10) : Sym2 (Fin 10) → ZMod 5 :=
  Sym2.lift ⟨h v, fun a b => h_symm v a b⟩

lemma f_ne : ∀ a b : Fin 10, P.Adj a b → f a b ≠ 0 := by decide +kernel

lemma conservation : ∀ v : Fin 10, ∑ e : P.edgeSet, H v e.val = 0 := by decide +kernel

end PetersenFlow

open PetersenFlow in
theorem solution (G : SimpleGraph (Fin 10)) [DecidableRel G.Adj]
    (hG : ∀ a b : Fin 10, G.Adj a b ↔
      ((a.val < 5 ∧ b.val < 5 ∧ (b.val = (a.val + 1) % 5 ∨ a.val = (b.val + 1) % 5)) ∨
       (5 ≤ a.val ∧ 5 ≤ b.val ∧
         ((b.val - 5) = ((a.val - 5) + 2) % 5 ∨ (a.val - 5) = ((b.val - 5) + 2) % 5)) ∨
       (a.val < 5 ∧ b.val = a.val + 5) ∨ (b.val < 5 ∧ a.val = b.val + 5))) :
    ∃ (orient : G.edgeSet → Bool) (flow : G.edgeSet → ZMod 5),
      (∀ e, flow e ≠ 0) ∧
      ∀ v : Fin 10,
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.2 = v then flow e
          else if orient e = false ∧ e.val.out.1 = v then flow e else 0) =
        ∑ e : G.edgeSet, (if orient e = true ∧ e.val.out.1 = v then flow e
          else if orient e = false ∧ e.val.out.2 = v then flow e else 0) := by
  have hGP : G = P := by ext a b; exact hG a b
  subst hGP
  have hinst : ‹DecidableRel P.Adj› = decP := Subsingleton.elim _ _
  subst hinst
  have hout : ∀ z : Sym2 (Fin 10), s(z.out.1, z.out.2) = z := fun z => z.out_eq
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
