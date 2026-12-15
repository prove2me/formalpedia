-- Prove2me | solution 1 for Erdos128.Slab.count_target
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:47:42.164406+00:00
-- url     : https://prove2.me/submissions/755bd6a4-7be1-4ddd-9825-d2fe34f6fe82

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab

section
namespace Erdos128.Slab

open Finset

noncomputable section

instance (S : Finset (Fin 5)) : Decidable (Indep S) := by unfold Indep; infer_instance

theorem count_ge : ∀ S : Finset (Fin 5), Indep S →
    (if S.card ≤ 1 then 3 else 2) ≤ (univ.filter fun i => pos S i = i ∨ pos S i = i + 2).card := by
  decide

theorem cyc_count : ∀ k : Fin 5, 2 ≤ (univ.filter fun i : Fin 5 => k = i ∨ k = i + 2).card := by
  decide

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

omit [Fintype V] [DecidableRel G.Adj] in
theorem not_triangle (hG : G.CliqueFree 3) {a b d : V} (hab : G.Adj a b) (had : G.Adj a d)
    (hbd : G.Adj b d) : False :=
  hG {a, b, d} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, had, hbd⟩)

omit [Fintype V] in
theorem nbrs_indep (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) : Indep (nbrs G c v) := by
  rintro j ⟨h1, h2⟩
  simp only [nbrs, mem_filter, mem_univ, true_and] at h1 h2
  exact not_triangle hG h1 h2 ((hC.adj j (j + 1)).mpr (Or.inl rfl))

omit [Fintype V] in
theorem fold_cyc (hC : IsInducedC5 G c) (i k : Fin 5) : fold G c i (c k) = k := by
  simp [fold, cyc, Function.leftInverse_invFun hC.inj k]

omit [Fintype V] in
theorem fold_off {i : Fin 5} {v : V} (hv : v ∉ cyc c) : fold G c i v = pos (nbrs G c v) i := by
  simp [fold, hv]

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}
theorem solution (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) (v : V) :
    ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) ≤
      ((univ.filter fun i => fold G c i v = i ∨ fold G c i v = i + 2).card : ℝ) := by
  norm_cast
  by_cases hv : v ∈ cyc c
  · obtain ⟨k, -, rfl⟩ := mem_image.mp hv
    have hU : c k ∉ U G c := by simp [U, hv]
    simp only [hU, if_false, fold_cyc hC]
    exact cyc_count k
  · simp only [fold_off hv]
    have hU : v ∈ U G c ↔ (nbrs G c v).card ≤ 1 := by simp [U, hv]
    have := count_ge _ (nbrs_indep hG hC v)
    by_cases h : (nbrs G c v).card ≤ 1
    · simpa [hU.mpr h, h] using this
    · simpa [mt hU.mp h, h] using this
