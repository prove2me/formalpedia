-- Prove2me | solution 1 for LefebvreVariations.petersen_weak_pentagon
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T15:47:12.822553+00:00
-- url     : https://prove2.me/submissions/a9241430-35e3-44bd-9b3e-4e76cc120d24

import Mathlib
import Definitions.hex_29.hex_f1.Def_opg434_weak_pentagon

open SimpleGraph

namespace PetersenWP

/-- Edge list of the statement's graph. -/
def edges : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
   (5, 7), (6, 8), (7, 9), (8, 5), (9, 6)]

def adjB (a b : Fin 10) : Bool := edges.contains (a.val, b.val) || edges.contains (b.val, a.val)

def P : SimpleGraph (Fin 10) where
  Adj a b := adjB a b = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel P.Adj := fun a b => by unfold P; infer_instance

/-- Labels: the classes {01,38,79}, {12,49,58}, {23,05,69}, {34,16,57}, {04,27,68}. -/
def colT : List ℕ :=
  [0, 0, 0, 0, 4, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 1, 0, 2, 0, 0, 0, 4, 0, 0,
   0, 0, 2, 0, 3, 0, 0, 0, 0, 0, 4, 0, 0, 3, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 3, 1, 0,
   0, 3, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0,
   0, 0, 0, 0, 1, 0, 2, 0, 0, 0]

def col (a b : Fin 10) : Fin 5 := ⟨colT.getD (10 * a.val + b.val) 0 % 5, Nat.mod_lt _ (by decide)⟩

/-- Bipartition after deleting label `i`, as a bitmask over the vertices. -/
def sideT : List ℕ := [116, 822, 402, 250, 554]

def side (i : Fin 5) (v : Fin 10) : Bool := (sideT.getD i.val 0).testBit v.val

lemma col_symm : ∀ a b : Fin 10, adjB a b = true → col a b = col b a := by decide +kernel

lemma bip : ∀ i : Fin 5, ∀ u v : Fin 10, adjB u v = true → col u v ≠ i → side i u ≠ side i v := by
  decide +kernel

lemma tri : ∀ a b c : Fin 10, adjB a b = true → adjB b c = true → ¬ adjB c a = true := by
  decide +kernel

lemma deg : ∀ v : Fin 10, (Finset.univ.filter fun w => adjB v w = true).card = 3 := by
  decide +kernel

lemma graph_eq : SimpleGraph.fromEdgeSet
      ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(0, 4),
        s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9),
        s(5, 7), s(6, 8), s(7, 9), s(8, 5), s(9, 6)} : Set (Sym2 (Fin 10))) = P := by
  ext a b
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
  change _ ↔ adjB a b = true
  fin_cases a <;> fin_cases b <;> decide

end PetersenWP

open PetersenWP in
theorem solution :
    OPG434.IsTriangleFreeCubic
        (SimpleGraph.fromEdgeSet
          ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(0, 4),
            s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9),
            s(5, 7), s(6, 8), s(7, 9), s(8, 5), s(9, 6)} : Set (Sym2 (Fin 10)))) ∧
    OPG434.HasWeakPentagonColoring
        (SimpleGraph.fromEdgeSet
          ({s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(0, 4),
            s(0, 5), s(1, 6), s(2, 7), s(3, 8), s(4, 9),
            s(5, 7), s(6, 8), s(7, 9), s(8, 5), s(9, 6)} : Set (Sym2 (Fin 10)))) := by
  rw [graph_eq]
  refine ⟨⟨fun a b c h1 h2 => tri a b c h1 h2, fun v => ?_⟩, ?_⟩
  · have : P.neighborSet v = ↑(Finset.univ.filter fun w => adjB v w = true) := by
      ext w; simp [P]
    rw [this, Set.encard_coe_eq_coe_finsetCard, deg v]
    rfl
  · exact ⟨⟨col, fun u v h => col_symm u v h⟩, fun i => ⟨side i, fun u v h hc => bip i u v h hc⟩⟩
