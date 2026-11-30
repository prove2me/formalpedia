-- Prove2me | solution 1 for ConstGapCircuits.CG.clifford_chain_part
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:51:56.168679+00:00
-- url     : https://prove2.me/submissions/5f043b6d-f1ec-4fbb-8e30-84fb2a677c6b

import Theorems.hex_c5.hex_f7.Thm_ConstGapCircuits_CG_knabe_chain
import Theorems.hex_ad.hex_db.Thm_ConstGapCircuits_CG_clifford_three_local_gap
import Theorems.hex_ea.hex_21.Thm_ConstGapCircuits_CG_avg_projector_norm
import Theorems.hex_ed.hex_06.Thm_ConstGapCircuits_CG_clifford_closure_edges
import Theorems.hex_8e.hex_b9.Thm_ConstGapCircuits_CG_closedGenerated_fixed
import Theorems.hex_a8.hex_ba.Thm_ConstGapCircuits_CG_subgroupProjector_spec
import Theorems.hex_26.hex_4e.Thm_ConstGapCircuits_CG_invariantProjector_spec
import Theorems.hex_fe.hex_49.Thm_ConstGapCircuits_CG_subgroupProjector_commute
import Theorems.hex_84.hex_67.Thm_ConstGapCircuits_CG_localUnitary_commute

open scoped ComplexOrder
open ConstGapCircuits

namespace ChainAux

theorem edge_disjoint (n : ℕ) (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    Disjoint (edgeSupport n i) (edgeSupport n j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [edgeSupport, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h2 | h2 <;> simp [Fin.ext_iff] at h2 <;> omega

theorem localClifford_commute {n : ℕ} (S T : Finset (Fin n)) (hST : Disjoint S T) :
    ∀ a ∈ localClifford S, ∀ b ∈ localClifford T, a * b = b * a := by
  intro a ha b hb
  apply Subtype.ext
  exact CG.localUnitary_commute S T hST _ ha _ hb

theorem closedGenerated_commute {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] (K K' : ClosedSubgroup G) (h : ∀ a ∈ K, ∀ b ∈ K', a * b = b * a) :
    ∀ a ∈ K, ∀ b ∈ K', a * b = b * a := h

end ChainAux

open ChainAux in
theorem solution (n : ℕ) (hn : 2 ≤ n) (ρ : UnitaryRep (Cl n)) :
    opNorm (chainProjector n localClifford ρ - invariantProjector ρ) ≤
      1 - 1 / (5 * ((n - 1 : ℕ) : ℝ)) := by
  set P : Fin (n - 1) → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
    fun j => subgroupProjector (localClifford (edgeSupport n j)) ρ with hPdef
  have hP : ∀ j, P j * P j = P j ∧ (P j).IsHermitian := fun j =>
    ⟨(CG.subgroupProjector_spec _ ρ).1, (CG.subgroupProjector_spec _ ρ).2.1⟩
  have hknabe := CG.knabe_chain (fun j => 1 - P j)
    (by
      intro j
      obtain ⟨h1, h2⟩ := hP j
      refine ⟨?_, ?_⟩
      · rw [sub_mul, mul_sub, mul_sub, h1]; simp
      · exact (Matrix.isHermitian_one).sub h2)
    (by
      intro i j hij
      have hc := CG.subgroupProjector_commute _ _ (localClifford_commute _ _ (edge_disjoint n i j hij)) ρ
      show (1 - P i) * (1 - P j) = (1 - P j) * (1 - P i)
      simp only [hPdef]
      rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub, hc]
      simp only [one_mul, mul_one]; abel)
    (3 / 5) (by norm_num)
    (by
      intro i j hij
      have hn3 : 3 ≤ n := by
        have := j.isLt; omega
      have := CG.clifford_three_local_gap n hn3 ρ i j hij
      simpa [hPdef] using this)
  have hcard : (Fintype.card (Fin (n - 1)) : ℝ) = ((n - 1 : ℕ) : ℝ) := by simp
  have hn1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ n - 1 := by omega
    exact_mod_cast this
  have hbound := CG.avg_projector_norm P (invariantProjector ρ) hP
    ⟨(CG.invariantProjector_spec ρ).1, (CG.invariantProjector_spec ρ).2.1⟩
    (by
      intro v
      rw [(CG.invariantProjector_spec ρ).2.2.2 v]
      constructor
      · intro h j
        rw [(CG.subgroupProjector_spec _ ρ).2.2.2 v]
        intro k _; exact h k
      · intro h
        have hS : ∀ s ∈ (⋃ j : Fin (n - 1), ((localClifford (edgeSupport n j)).toSubgroup : Set (Cl n))),
            Matrix.mulVec (ρ.hom s : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) v = v := by
          intro s hs
          rw [Set.mem_iUnion] at hs
          obtain ⟨j, hj⟩ := hs
          have hj' := h j
          rw [(CG.subgroupProjector_spec _ ρ).2.2.2 v] at hj'
          exact hj' s hj
        have hall := (CG.closedGenerated_fixed _ ρ v).2 hS
        intro g
        apply hall g
        show g ∈ (Subgroup.closure _).topologicalClosure
        rw [CG.clifford_closure_edges n hn]
        exact Subgroup.le_topologicalClosure _ trivial)
    (1 / 5) (by norm_num) (by rw [hcard]; linarith)
    (by
      have h' : ((2 * (3 / 5 : ℝ) - 1 : ℝ) : ℂ) = ((1 / 5 : ℝ) : ℂ) := by norm_num
      rw [h'] at hknabe
      exact hknabe)
  have heq : chainProjector n localClifford ρ = (Fintype.card (Fin (n - 1)) : ℂ)⁻¹ • ∑ j, P j := by
    simp [chainProjector, hPdef]
  rw [heq]
  rw [hcard] at hbound
  have : (1 / 5 : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 / (5 * ((n - 1 : ℕ) : ℝ)) := by
    field_simp
  linarith
