-- Prove2me | solution 1 for SierpinskiSeparates.exists_embeddable
-- status  : ACCEPTED   (prove)
-- author  : @세리나
-- created : 2026-11-28T06:27:56.935056+00:00
-- url     : https://prove2.me/submissions/301abddf-aea9-4943-9308-d7f387b70309

import Mathlib
import Definitions.hex_f9.hex_28.Def_KnotsInsideFractals_fractals
import Definitions.hex_d2.hex_db.Def_KnotsInsideFractals_knots

open Set KnotsInsideFractals
set_option autoImplicit false

private noncomputable def triangleVertex (i : Fin 3) : R3 := tetV (Fin.castLE (by decide) i)

private lemma triangleIndependent : AffineIndependent ℝ triangleVertex := by
  rw [affineIndependent_iff_of_fintype]
  intro w hsum hzero i
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum (0 : R3)] at hzero
  have hx := congrFun hzero (0 : Fin 3)
  have hy := congrFun hzero (1 : Fin 3)
  norm_num [Finset.weightedVSubOfPoint_apply, vsub_eq_sub, Finset.sum_apply,
    Fin.sum_univ_three, triangleVertex, Fin.castLE, tetV, Pi.smul_apply, smul_eq_mul] at hx hy
  have h2 : w 2 = 0 := hy
  have h1 : w 1 = 0 := by simpa [h2] using hx
  have h0 : w 0 = 0 := by simpa [Fin.sum_univ_three, h1, h2] using hsum
  fin_cases i <;> assumption

private def triangleEnds (i : Fin 3) : Finset (Fin 3) := {i, next (by decide) i}

private lemma triangleEndsMeet : ∀ i j : Fin 3, i ≠ j →
    triangleEnds i ∩ triangleEnds j =
      (if next (by decide) i = j then {j}
        else if next (by decide) j = i then {i} else ∅) := by decide

private lemma triangleSimple : ∀ i j : Fin 3, i ≠ j →
    edge triangleVertex (by decide) i ∩ edge triangleVertex (by decide) j ⊆
      if next (by decide) i = j then {triangleVertex j}
      else if next (by decide) j = i then {triangleVertex i} else ∅ := by
  classical
  intro i j hij
  let vertices : Finset R3 := Finset.univ.image triangleVertex
  have hi : ((triangleEnds i).image triangleVertex) ⊆ vertices :=
    Finset.image_subset_image (Finset.subset_univ _)
  have hj : ((triangleEnds j).image triangleVertex) ⊆ vertices :=
    Finset.image_subset_image (Finset.subset_univ _)
  have affine : AffineIndependent ℝ (fun v : vertices => (v : R3)) := by
    have heq : (vertices : Set R3) = Set.range triangleVertex := by simp [vertices]
    change AffineIndependent ℝ (fun v : (vertices : Set R3) => (v : R3))
    rw [heq]
    exact triangleIndependent.range
  have hull (k : Fin 3) :
      convexHull ℝ (((triangleEnds k).image triangleVertex : Finset R3) : Set R3) =
        edge triangleVertex (by decide) k := by
    simp [triangleEnds, edge, convexHull_pair]
  rw [← hull i, ← hull j, ← affine.convexHull_inter hi hj,
      ← Finset.coe_inter, ← Finset.image_inter _ _ triangleIndependent.injective, triangleEndsMeet i j hij]
  by_cases h : next (by decide) i = j
  · simp [h]
  · by_cases h' : next (by decide) j = i <;> simp [h, h']

theorem solution : ∃ K : PolygonalKnot, ∃ n, EmbedsInSierpinski K n := by
  let K : PolygonalKnot := ⟨3, by decide, triangleVertex, triangleIndependent.injective, triangleSimple⟩
  refine ⟨K, 0, K, ?_, ?_⟩
  · intro p hp
    change p ∈ ⋃ i : Fin 3, edge triangleVertex (by decide) i at hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
    change p ∈ ⋃ vs ∈ sierpinskiTets 0, ⋃ j : Fin 4, ⋃ k : Fin 4, segment ℝ (vs j) (vs k)
    refine Set.mem_iUnion.mpr ⟨tetV, Set.mem_iUnion.mpr ⟨by simp [sierpinskiTets], ?_⟩⟩
    exact Set.mem_iUnion.mpr ⟨Fin.castLE (by decide) i, Set.mem_iUnion.mpr
      ⟨Fin.castLE (by decide) (next (by decide) i), hi⟩⟩
  · refine ⟨Prod.fst, continuous_fst, ?_, ?_, ?_, ?_⟩
    · intro t
      exact Function.bijective_id
    · intro t
      change Continuous (Function.invFun (@id R3))
      have inv : Function.invFun (@id R3) = id := funext
        (Function.leftInverse_invFun Function.injective_id)
      rw [inv]
      exact continuous_id
    · intro x
      rfl
    · exact Set.image_id _
