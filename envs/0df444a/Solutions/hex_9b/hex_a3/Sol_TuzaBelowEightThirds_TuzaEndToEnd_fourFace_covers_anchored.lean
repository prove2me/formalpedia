-- Prove2me | solution 1 for TuzaBelowEightThirds.TuzaEndToEnd.fourFace_covers_anchored
-- status  : ACCEPTED   (prove)
-- author  : @geoboy
-- created : 2026-12-17T21:03:46.571796+00:00
-- url     : https://prove2.me/submissions/62916d52-68a2-4ea3-aa0b-1f6fab87cc4c

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_1b.hex_22.Def_TuzaBelowEightThirds_TuzaCore_part1
import Definitions.hex_8c.hex_0b.Def_TuzaBelowEightThirds_TuzaAppendixA_part1
import Theorems.hex_e2.hex_09.Thm_TuzaBelowEightThirds_TuzaEndToEnd_mem_opposite_of_meets_one_vertex_shared

namespace TuzaBelowEightThirds

namespace TuzaEndToEnd

open Finset


section GeometryHelpers

variable {V : Type*} [DecidableEq V]


/-- Two-face test: if two distinct triangles share an edge `s(u, v)`, then any
triangle meeting both contains either the shared edge `s(u, v)` or the opposite
edge `s(z, x)` joining their off-spine vertices. -/
theorem two_face_test {T₁ T₂ T : Finset V} {u v z x : V}
    (hT₁ : T₁ = {u, v, z}) (hT₂ : T₂ = {u, v, x})
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hux : u ≠ x) (hvx : v ≠ x) (hzx : z ≠ x)
    (h1 : ¬ Disjoint (triEdges T) (triEdges T₁))
    (h2 : ¬ Disjoint (triEdges T) (triEdges T₂)) :
    s(u, v) ∈ triEdges T ∨ s(z, x) ∈ triEdges T := by
  by_cases huvT : s(u, v) ∈ triEdges T
  · exact Or.inl huvT
  · right
    rw [Finset.not_disjoint_iff] at h1 h2
    obtain ⟨e₁, he₁T, he₁1⟩ := h1
    obtain ⟨e₂, he₂T, he₂2⟩ := h2
    rw [hT₁, triEdges_triple huv huz hvz] at he₁1
    rw [hT₂, triEdges_triple huv hux hvx] at he₂2
    have hzT : z ∈ T := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁1
      rcases he₁1 with rfl | rfl | rfl
      · exact (huvT he₁T).elim
      · exact mem_of_mem_edge_of_mem_triEdges he₁T (by simp)
      · exact mem_of_mem_edge_of_mem_triEdges he₁T (by simp)
    have hxT : x ∈ T := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₂2
      rcases he₂2 with rfl | rfl | rfl
      · exact (huvT he₂T).elim
      · exact mem_of_mem_edge_of_mem_triEdges he₂T (by simp)
      · exact mem_of_mem_edge_of_mem_triEdges he₂T (by simp)
    exact mem_triEdges_mk_iff.mpr ⟨hzT, hxT, hzx⟩

/-- No 3-vertex triangle can share an edge with each of two vertex-disjoint sets. -/
theorem not_meets_both_of_vertex_disjoint {T T₁ T₂ : Finset V}
    (hT : T.card = 3) (hdisj : Disjoint T₁ T₂)
    (h1 : ¬ Disjoint (triEdges T) (triEdges T₁))
    (h2 : ¬ Disjoint (triEdges T) (triEdges T₂)) : False := by
  rw [Finset.not_disjoint_iff] at h1 h2
  obtain ⟨e₁, he₁T, he₁1⟩ := h1
  obtain ⟨e₂, he₂T, he₂2⟩ := h2
  obtain ⟨a, ha1, b, hb1, hab, rfl⟩ := mem_triEdges_iff.mp he₁1
  obtain ⟨c, hc2, d, hd2, hcd, rfl⟩ := mem_triEdges_iff.mp he₂2
  have haT : a ∈ T := mem_of_mem_edge_of_mem_triEdges he₁T (by simp)
  have hbT : b ∈ T := mem_of_mem_edge_of_mem_triEdges he₁T (by simp)
  have hcT : c ∈ T := mem_of_mem_edge_of_mem_triEdges he₂T (by simp)
  have hdT : d ∈ T := mem_of_mem_edge_of_mem_triEdges he₂T (by simp)
  have hsub : ({a, b} : Finset V) ∪ {c, d} ⊆ T := by
    intro y hy
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with (rfl | rfl) | (rfl | rfl) <;> assumption
  have hd_ab_cd : Disjoint ({a, b} : Finset V) {c, d} := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy1 hy2
    have hyT1 : y ∈ T₁ := by rcases hy1 with rfl | rfl <;> assumption
    have hyT2 : y ∈ T₂ := by rcases hy2 with rfl | rfl <;> assumption
    exact Finset.disjoint_left.mp hdisj hyT1 hyT2
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd_ab_cd, Finset.card_pair hab, Finset.card_pair hcd, hT] at hcard
  omega


end GeometryHelpers


section RegionalBound

variable {V : Type*} [DecidableEq V]


end RegionalBound


section BoundaryGroups

variable {V : Type*} [DecidableEq V]


end BoundaryGroups


section BoundaryDecomposition

variable {V : Type*} [DecidableEq V]


end BoundaryDecomposition

end TuzaEndToEnd

end TuzaBelowEightThirds

open TuzaBelowEightThirds TuzaBelowEightThirds.TuzaEndToEnd
open Finset
variable {V : Type*} [DecidableEq V]

theorem solution {T₁ T₂ T₃ T₄ T : Finset V}
    (fc : FourFaceCase V T₁ T₂ T₃ T₄) (hT : T.card = 3)
    (h13 : ¬ Disjoint (triEdges T) (triEdges T₁ ∪ triEdges T₃))
    (h14 : ¬ Disjoint (triEdges T) (triEdges T₁ ∪ triEdges T₄))
    (h24 : ¬ Disjoint (triEdges T) (triEdges T₂ ∪ triEdges T₄)) :
    ¬ Disjoint (triEdges T) (fourFaceBase fc ∪ fourFaceExtra fc) := by
  have hpairs : (¬ Disjoint (triEdges T) (triEdges T₁) ∧ ¬ Disjoint (triEdges T) (triEdges T₂)) ∨
      (¬ Disjoint (triEdges T) (triEdges T₁) ∧ ¬ Disjoint (triEdges T) (triEdges T₄)) ∨
      (¬ Disjoint (triEdges T) (triEdges T₃) ∧ ¬ Disjoint (triEdges T) (triEdges T₄)) := by
    by_cases h1 : Disjoint (triEdges T) (triEdges T₁)
    · right; right
      exact ⟨fun h3 => h13 (Finset.disjoint_union_right.mpr ⟨h1, h3⟩),
             fun h4 => h14 (Finset.disjoint_union_right.mpr ⟨h1, h4⟩)⟩
    · by_cases h4 : Disjoint (triEdges T) (triEdges T₄)
      · left
        exact ⟨h1, fun h2 => h24 (Finset.disjoint_union_right.mpr ⟨h2, h4⟩)⟩
      · right; left
        exact ⟨h1, h4⟩
  cases fc with
  | case1 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    rcases hpairs with ⟨hm1, hm2⟩ | ⟨hm1, hm4⟩ | ⟨hm3, hm4⟩
    · have hT₂' : T₂ = {v, c, w} := by rw [hT₂]; ext a; simp [or_comm]
      rcases two_face_test hT₁ hT₂' hvc hvx hcx hvw hwc.symm hwx.symm hm1 hm2 with h | h
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceBase])
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceExtra])
    · exfalso
      have hvdisj : Disjoint T₁ T₄ := by
        rw [hT₁, hT₄, Finset.disjoint_left]
        intro a ha1 ha4
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha4
        rcases ha1 with rfl | rfl | rfl <;> rcases ha4 with h | h | h <;> simp_all
      exact not_meets_both_of_vertex_disjoint hT hvdisj hm1 hm4
    · have hT₃' : T₃ = {w, d, v} := by rw [hT₃]; ext a; simp [or_left_comm, or_comm]
      rcases two_face_test hT₃' hT₄ hwd hvw.symm hvd.symm hwz hdz hvz hm3 hm4 with h | h
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceBase])
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceExtra])
  | case2 v w c d x hvw hvc hvd hvx hwc hwd hwx hcd hcx hdx hT₁ hT₂ hT₃ hT₄ =>
    rcases hpairs with ⟨hm1, _⟩ | ⟨hm1, _⟩ | ⟨hm3, hm4⟩
    · rw [Finset.not_disjoint_iff] at hm1
      obtain ⟨e, heT, he1⟩ := hm1
      rw [hT₁, triEdges_triple hvc hvx hcx] at he1
      exact fun hd => Finset.disjoint_left.mp hd heT (by
        simp only [fourFaceBase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he1 ⊢
        rcases he1 with rfl | rfl | rfl <;> simp)
    · rw [Finset.not_disjoint_iff] at hm1
      obtain ⟨e, heT, he1⟩ := hm1
      rw [hT₁, triEdges_triple hvc hvx hcx] at he1
      exact fun hd => Finset.disjoint_left.mp hd heT (by
        simp only [fourFaceBase, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he1 ⊢
        rcases he1 with rfl | rfl | rfl <;> simp)
    · have hT₃' : T₃ = {w, d, v} := by rw [hT₃]; ext a; simp [or_left_comm, or_comm]
      rcases two_face_test hT₃' hT₄ hwd hvw.symm hvd.symm hwx hdx hvx hm3 hm4 with h | h
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceBase])
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceBase])
  | case3 v w c d x z hvw hvc hvd hvx hvz hwc hwd hwx hwz hcd hcx hcz hdx hdz hxz hT₁ hT₂ hT₃ hT₄ =>
    rcases hpairs with ⟨hm1, hm2⟩ | ⟨hm1, hm4⟩ | ⟨hm3, hm4⟩
    · have hT₂' : T₂ = {v, c, w} := by rw [hT₂]; ext a; simp [or_comm]
      rcases two_face_test hT₁ hT₂' hvc hvx hcx hvw hwc.symm hwx.symm hm1 hm2 with h | h
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceBase])
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceExtra])
    · by_cases hvcT : s(v, c) ∈ triEdges T
      · exact fun hd => Finset.disjoint_left.mp hd hvcT (by simp [fourFaceBase])
      · by_cases hvdT : s(v, d) ∈ triEdges T
        · exact fun hd => Finset.disjoint_left.mp hd hvdT (by simp [fourFaceBase])
        · have hxzT := mem_opposite_of_meets_one_vertex_shared hT hT₁ hT₄
            hvc hvx hcx hvd hvz hdz hcd hcz hdx.symm hxz hm1 hm4 hvcT hvdT
          exact fun hd => Finset.disjoint_left.mp hd hxzT (by simp [fourFaceExtra])
    · have hT₃' : T₃ = {v, d, w} := by rw [hT₃]; ext a; simp [or_comm]
      rcases two_face_test hT₃' hT₄ hvd hvw hwd.symm hvz hdz hwz hm3 hm4 with h | h
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceBase])
      · exact fun hd => Finset.disjoint_left.mp hd h (by simp [fourFaceExtra])
