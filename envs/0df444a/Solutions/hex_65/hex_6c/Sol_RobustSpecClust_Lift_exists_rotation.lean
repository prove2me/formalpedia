-- Prove2me | solution 1 for RobustSpecClust.Lift.exists_rotation
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:20:34.474518+00:00
-- url     : https://prove2.me/submissions/3ddddfbc-fb17-4c29-b9dc-99dc24fc7864

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open scoped BigOperators

theorem solution {N r : ℕ} (G : Matrix (Fin N) (Fin r) ℝ)
    (hbinary : ∀ i j, (G * G.transpose) i j = 0 ∨ (G * G.transpose) i j = 1) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin r) ℝ,
      (∀ i k, (G * O) i k = 0 ∨ (G * O) i k = 1) ∧
      ∀ i, ∑ k, (G * O) i k ≤ 1 := by
  classical
  let E := EuclideanSpace ℝ (Fin r)
  let V : Fin N → E := fun i => WithLp.toLp 2 (G i)
  have hinner (i j : Fin N) : inner ℝ (V i) (V j) = (G * G.transpose) i j := by
    change (∑ k : Fin r, inner ℝ (G i k) (G j k)) = ∑ k : Fin r, G i k * G j k
    simp only [Real.inner_apply]
  have hself (i : Fin N) (hi : V i ≠ 0) : inner ℝ (V i) (V i) = 1 := by
    rcases hbinary i i with h | h
    · exact (hi (inner_self_eq_zero.mp ((hinner i i).trans h))).elim
    · exact (hinner i i).trans h
  have hnorm (i : Fin N) (hi : V i ≠ 0) : ‖V i‖ = 1 := by
    have h := hself i hi
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg (V i)]
  have horth (i j : Fin N) (hi : V i ≠ 0) (hj : V j ≠ 0)
      (hij : V i ≠ V j) : inner ℝ (V i) (V j) = 0 := by
    rcases hbinary i j with h | h
    · exact (hinner i j).trans h
    · have hd : ‖V i - V j‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hnorm i hi, hnorm j hj, (hinner i j).trans h]
        norm_num
      have hz : ‖V i - V j‖ = 0 := by nlinarith [norm_nonneg (V i - V j)]
      exact (hij (sub_eq_zero.mp (norm_eq_zero.mp hz))).elim
  let S : Set E := {x | ∃ i : Fin N, V i = x ∧ x ≠ 0}
  have hS : Orthonormal ℝ ((↑) : S → E) := by
    constructor
    · intro x
      obtain ⟨i, hi, hn⟩ := x.property
      simpa only [hi] using hnorm i (hi ▸ hn)
    · intro x y hxy
      obtain ⟨i, hi, hn⟩ := x.property
      obtain ⟨j, hj, hm⟩ := y.property
      have hij : V i ≠ V j := by
        intro heq
        exact hxy (Subtype.ext (hi.symm.trans (heq.trans hj)))
      simpa only [hi, hj] using horth i j (hi ▸ hn) (hj ▸ hm) hij
  obtain ⟨T, b, hST, hb⟩ := hS.exists_orthonormalBasis_extension
  have hcard : Fintype.card T = Fintype.card (Fin r) := by
    rw [← Module.finrank_eq_card_basis b.toBasis]
    exact finrank_euclideanSpace
  let e : T ≃ Fin r := Fintype.equivOfCardEq hcard
  let b' : OrthonormalBasis (Fin r) ℝ E := b.reindex e
  have hbV (i : Fin N) (hi : V i ≠ 0) : ∃ j : Fin r, b' j = V i := by
    have ht : V i ∈ T := hST (show V i ∈ S from ⟨i, rfl, hi⟩)
    refine ⟨e ⟨V i, ht⟩, ?_⟩
    rw [show b' (e ⟨V i, ht⟩) = b (e.symm (e ⟨V i, ht⟩)) from b.reindex_apply e _,
      e.symm_apply_apply]
    exact congrFun hb ⟨V i, ht⟩
  let O : Matrix (Fin r) (Fin r) ℝ := fun k j => b' j k
  have hO : O ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
    change O ∈ Matrix.unitaryGroup (Fin r) ℝ
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    calc
      _ = inner ℝ (b' i) (b' j) := by
        change (∑ k : Fin r, (b' i k) * (b' j k)) =
          ∑ k : Fin r, inner ℝ (b' i k) (b' j k)
        simp only [Real.inner_apply]
      _ = if i = j then 1 else 0 := orthonormal_iff_ite.mp b'.orthonormal i j
      _ = (1 : Matrix (Fin r) (Fin r) ℝ) i j := by simp [Matrix.one_apply]
  have hGO (i : Fin N) (k : Fin r) : (G * O) i k = inner ℝ (V i) (b' k) := by
    change (∑ l : Fin r, G i l * b' k l) =
      ∑ l : Fin r, inner ℝ (G i l) (b' k l)
    simp only [Real.inner_apply]
  have hrow (i : Fin N) : (∀ k, (G * O) i k = 0) ∨
      ∃ j, ∀ k, (G * O) i k = if j = k then 1 else 0 := by
    by_cases hi : V i = 0
    · exact Or.inl (fun k => by rw [hGO, hi, inner_zero_left])
    · obtain ⟨j, hj⟩ := hbV i hi
      refine Or.inr ⟨j, fun k => ?_⟩
      rw [hGO, ← hj]
      exact orthonormal_iff_ite.mp b'.orthonormal j k
  refine ⟨O, hO, ?_, ?_⟩
  · intro i k
    rcases hrow i with h | ⟨j, h⟩
    · exact Or.inl (h k)
    · by_cases hj : j = k
      · exact Or.inr (by simpa [hj] using h k)
      · exact Or.inl (by simpa [hj] using h k)
  · intro i
    rcases hrow i with h | ⟨j, h⟩
    · simp [h]
    · simp [h]

#print axioms solution
