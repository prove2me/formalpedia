-- Prove2me | solution 1 for HardCoreBochner.lamMin_induced_ge
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:36:03.6444+00:00
-- url     : https://prove2.me/submissions/3fbbf42a-c560-4d7b-88a0-1b84e3b4c9d3

import Definitions.hex_24.hex_04.Def_BlockBochner_lamMin
import Mathlib
import Definitions.hex_94.hex_ec.Def_HardCoreBochner_lamMin

section
namespace HardCoreBochner.Dev.Spec

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem rayleigh_ge (A : Matrix n n ℝ) (hA : A.IsHermitian) (x : n → ℝ) :
    BlockBochner.lamMin A * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  set c := BlockBochner.lamMin A with hc
  have hherm : (A - c • (1 : Matrix n n ℝ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, Matrix.conjTranspose_one]
    simp
  have hB : (A - c • (1 : Matrix n n ℝ)).PosSemidef := by
    rw [posSemidef_iff_isHermitian_and_spectrum_nonneg]
    refine ⟨hherm, ?_⟩
    intro a ha
    have e : A - c • (1 : Matrix n n ℝ) = A - algebraMap ℝ (Matrix n n ℝ) c := by
      simp [Algebra.algebraMap_eq_smul_one]
    rw [e, ← spectrum.sub_singleton_eq] at ha
    obtain ⟨b, hb, d, hd, rfl⟩ := ha
    simp only [Set.mem_singleton_iff] at hd; subst hd
    have : c ≤ b := by
      have hbdd : BddBelow (spectrum ℝ A) := by
        rw [hA.spectrum_real_eq_range_eigenvalues]; exact (Set.finite_range _).bddBelow
      exact csInf_le hbdd hb
    simp only [Set.mem_setOf_eq]; linarith
  have := hB.dotProduct_mulVec_nonneg x
  simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] at this
  simp only [star_trivial] at this
  linarith

theorem exists_eigvec {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℝ) (l : ℝ)
    (hl : l ∈ spectrum ℝ B) : ∃ x : m → ℝ, x ≠ 0 ∧ B *ᵥ x = l • x := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hl
  have h0 : (algebraMap ℝ (Matrix m m ℝ) l - B).det = 0 := hl
  obtain ⟨x, hx, hx2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  refine ⟨x, hx, ?_⟩
  have : (algebraMap ℝ (Matrix m m ℝ) l - B) *ᵥ x = 0 := hx2
  rw [Matrix.sub_mulVec, sub_eq_zero] at this
  rw [← this]
  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]

theorem lamMin_ge_of_rayleigh {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℝ) (c : ℝ)
    (hc0 : c ≤ 0) (hc : ∀ x : m → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : c ≤ BlockBochner.lamMin B := by
  unfold BlockBochner.lamMin
  by_cases hne : (spectrum ℝ B).Nonempty
  · apply le_csInf hne
    intro l hl
    obtain ⟨x, hx, hBx⟩ := exists_eigvec B l hl
    have h1 := hc x
    rw [hBx, dotProduct_smul, smul_eq_mul] at h1
    have h2 : 0 < x ⬝ᵥ x := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
      calc (0:ℝ) < x i * x i := mul_self_pos.mpr hi
        _ ≤ x ⬝ᵥ x := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    nlinarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]; exact hc0

end HardCoreBochner.Dev.Spec
end

section
namespace HardCoreBochner

open Matrix

namespace Dev.LM
open HardCoreBochner.Dev.Spec

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem herm : (G.adjMatrix ℝ).IsHermitian := by
  unfold Matrix.IsHermitian
  ext i j
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

theorem lamMin_nonpos : lamMin G ≤ 0 := by
  rcases isEmpty_or_nonempty V with h | ⟨⟨i⟩⟩
  · unfold lamMin BlockBochner.lamMin
    rw [spectrum.of_subsingleton, Real.sInf_empty]
  · have := rayleigh_ge (G.adjMatrix ℝ) (herm G) (Pi.single i 1)
    have e1 : (Pi.single i (1:ℝ) : V → ℝ) ⬝ᵥ (Pi.single i (1:ℝ)) = 1 := by simp
    have e2 : (Pi.single i (1:ℝ) : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ (Pi.single i (1:ℝ))) = 0 := by
      simp [Matrix.mulVec_single_one, SimpleGraph.adjMatrix_apply]
    rw [e1, e2] at this
    unfold lamMin; linarith

theorem sum_ext (S : Finset V) (g : V → ℝ) (hg : ∀ v ∉ S, g v = 0) :
    ∑ v, g v = ∑ s : S, g s.1 := by
  rw [Finset.sum_coe_sort S g]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hg v hv)).symm

end Dev.LM

theorem chk_lamMin_induced_ge {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    lamMin G ≤
      BlockBochner.lamMin ((G.adjMatrix ℝ).submatrix (fun i : S => (i : V)) (fun i : S => (i : V))) := by
  apply Dev.Spec.lamMin_ge_of_rayleigh _ _ (Dev.LM.lamMin_nonpos G)
  intro y
  set x : V → ℝ := fun v => if h : v ∈ S then y ⟨v, h⟩ else 0 with hx
  have h1 := Dev.Spec.rayleigh_ge (G.adjMatrix ℝ) (Dev.LM.herm G) x
  have hxx : x ⬝ᵥ x = y ⬝ᵥ y := by
    unfold dotProduct
    rw [Dev.LM.sum_ext S (fun v => x v * x v) (fun v hv => by simp [hx, hv])]
    apply Finset.sum_congr rfl; intro s _; simp [hx]
  have hxA : x ⬝ᵥ ((G.adjMatrix ℝ) *ᵥ x) =
      y ⬝ᵥ (((G.adjMatrix ℝ).submatrix (fun i : S => (i : V)) (fun i : S => (i : V))) *ᵥ y) := by
    unfold dotProduct Matrix.mulVec
    rw [Dev.LM.sum_ext S _ (fun v hv => by simp [hx, hv])]
    apply Finset.sum_congr rfl; intro s _
    simp only [hx, s.2, dif_pos]
    congr 1
    unfold dotProduct
    rw [Dev.LM.sum_ext S (fun w => (G.adjMatrix ℝ) s.1 w * x w) (fun w hw => by simp [hx, hw])]
    apply Finset.sum_congr rfl; intro t _
    simp [hx, Matrix.submatrix_apply]
  rw [hxx, hxA] at h1
  exact h1

end HardCoreBochner
end

theorem solution : type_of% @HardCoreBochner.chk_lamMin_induced_ge := @HardCoreBochner.chk_lamMin_induced_ge
