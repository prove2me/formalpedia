-- Prove2me | solution 1 for EFXMultigraph.choose_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:41:34.832703+00:00
-- url     : https://prove2.me/submissions/f0789fdf-3344-4289-b036-b94c5746ef65

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib

set_option autoImplicit false

open Classical

namespace EFXMultigraph.PROG

open EFXMultigraph

variable {n m : ℕ}

/-- The candidate unit bundles agent `i` may hold, as a finset (`a_{i,j}`, `b_{j,i}`, `j ≠ i`). -/
noncomputable def candSet (a b : Fin n → Fin n → Finset (Fin m)) (i : Fin n) :
    Finset (Finset (Fin m)) :=
  (Finset.univ.filter fun j => j ≠ i).biUnion fun j => {a i j, b j i}

/-- The free candidates. -/
noncomputable def freeSet (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (i : Fin n) :
    Finset (Finset (Fin m)) :=
  (candSet a b i).filter fun B => Disjoint B (allocated X)

/-- The queried pairs. -/
def chooseL (a b : Fin n → Fin n → Finset (Fin m)) (i : Fin n) : List (Fin n × Finset (Fin m)) :=
  (List.finRange n).flatMap fun j => [(i, a i j), (i, b j i)]

lemma chooseL_length (a b : Fin n → Fin n → Finset (Fin m)) (i : Fin n) :
    (chooseL a b i).length = 2 * n := by
  simp [chooseL, List.length_flatMap, List.sum_replicate]; omega

/-- The pure choice: a maximiser of `w i` among the free candidates, or `∅`. -/
noncomputable def chooseOf (a b : Fin n → Fin n → Finset (Fin m)) (X : Alloc n m) (i : Fin n)
    (w : Fin n → Finset (Fin m) → ℝ) : Finset (Fin m) :=
  if h : (freeSet a b X i).Nonempty then
    Classical.choose (Finset.exists_max_image (freeSet a b X i) (w i) h)
  else ∅

lemma mem_freeSet_iff {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i : Fin n)
    (B : Finset (Fin m)) : B ∈ freeSet U.a U.b X i ↔ FreeCandidate U X i B := by
  simp only [freeSet, candSet, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, FreeCandidate]

lemma isChoose_chooseOf {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i : Fin n) :
    IsChoose U X i (chooseOf U.a U.b X i (OracleProg.restrictTo (chooseL U.a U.b i) I.v)) := by
  have hL : ∀ B, FreeCandidate U X i B →
      OracleProg.restrictTo (chooseL U.a U.b i) I.v i B = I.v i B := by
    rintro B ⟨⟨j, hj, hB⟩, -⟩
    apply OracleProg.restrictTo_of_mem
    simp only [chooseL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq]
    exact ⟨j, by rcases hB with h | h <;> simp [h]⟩
  constructor
  · intro hex
    have hne : (freeSet U.a U.b X i).Nonempty := by
      obtain ⟨B', hB'⟩ := hex; exact ⟨B', (mem_freeSet_iff U X i B').2 hB'⟩
    simp only [chooseOf, hne, dite_true]
    obtain ⟨hmem, hmax⟩ := Classical.choose_spec
      (Finset.exists_max_image (freeSet U.a U.b X i)
        ((OracleProg.restrictTo (chooseL U.a U.b i) I.v) i) hne)
    have hfc := (mem_freeSet_iff U X i _).1 hmem
    refine ⟨hfc, fun B' hB' => ?_⟩
    have := hmax B' ((mem_freeSet_iff U X i B').2 hB')
    rwa [hL B' hB', hL _ hfc] at this
  · intro hno
    have hne : ¬ (freeSet U.a U.b X i).Nonempty := by
      rintro ⟨B', hB'⟩; exact hno ⟨B', (mem_freeSet_iff U X i B').1 hB'⟩
    simp only [chooseOf, hne, dite_false]

end EFXMultigraph.PROG

open EFXMultigraph EFXMultigraph.PROG in
theorem solution :
    ∃ (C : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m) (i : Fin n),
        IsChoose U X i ((C n m I.graph U.a U.b X i).eval I.v) ∧
          (C n m I.graph U.a U.b X i).queries I.v ≤ p.eval (n + m) := by
  refine ⟨fun n m _ a b X i => OracleProg.bind (OracleProg.ask (chooseL a b i))
    (fun w => OracleProg.ret (chooseOf a b X i w)), 2 * Polynomial.X, ?_⟩
  intro n m I U X i
  refine ⟨by simpa using isChoose_chooseOf U X i, ?_⟩
  simp [chooseL_length]
