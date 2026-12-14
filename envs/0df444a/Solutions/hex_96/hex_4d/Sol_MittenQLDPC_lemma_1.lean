-- Prove2me | solution 1 for MittenQLDPC.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:30:23.473696+00:00
-- url     : https://prove2.me/submissions/5b4c3613-70bf-42a9-a962-68fb0410ba3a

import Mathlib
import Definitions.hex_02.hex_05.Def_MittenQLDPC_CanonicalBasis

set_option autoImplicit false

open Matrix Kronecker

noncomputable section

open MittenQLDPC
open ZSZLPCodes

namespace P2M_964ddbb6

set_option linter.unusedSectionVars false

variable {n m1 m2 ι : Type*} [Fintype n] [Fintype m1] [Fintype m2] [Fintype ι] [DecidableEq ι]

lemma dot_eq_zero_of_mem_rowSpace (H : Matrix m1 n (ZMod 2)) (z : n → ZMod 2) (hz : H *ᵥ z = 0)
    (v : n → ZMod 2) (hv : v ∈ rowSpace H) : v ⬝ᵥ z = 0 := by
  unfold rowSpace at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have := congrFun hz i
    simpa [mulVec] using this
  | zero => simp
  | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_dotProduct, hx, smul_zero]

lemma sum_dot_eq (X Z : ι → n → ZMod 2)
    (hXZ : ∀ i j, X i ⬝ᵥ Z j = if i = j then 1 else 0) (c : ι → ZMod 2) (j : ι) :
    (∑ i, c i • X i) ⬝ᵥ Z j = c j := by
  rw [sum_dotProduct]
  simp only [smul_dotProduct, hXZ, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp

theorem key (H1 : Matrix m1 n (ZMod 2)) (H2 : Matrix m2 n (ZMod 2)) (hCSS : H1 * H2ᵀ = 0)
    (X Z : ι → n → ZMod 2)
    (hcard : (Fintype.card ι : ℤ) = (Fintype.card n : ℤ) - (H1.rank : ℤ) - (H2.rank : ℤ))
    (hX : ∀ i, H2 *ᵥ X i = 0) (hZ : ∀ i, H1 *ᵥ Z i = 0)
    (hXZ : ∀ i j, X i ⬝ᵥ Z j = if i = j then 1 else 0) :
    (∀ i, X i ∉ rowSpace H1) ∧
    (∀ c : ι → ZMod 2, (∑ i, c i • X i) ∈ rowSpace H1 → c = 0) ∧
    ∀ x : n → ZMod 2, H2 *ᵥ x = 0 → ∃ c : ι → ZMod 2, x - ∑ i, c i • X i ∈ rowSpace H1 := by
  have hind : ∀ c : ι → ZMod 2, (∑ i, c i • X i) ∈ rowSpace H1 → c = 0 := by
    intro c hc
    funext j
    have h1 := dot_eq_zero_of_mem_rowSpace H1 (Z j) (hZ j) _ hc
    rw [sum_dot_eq X Z hXZ c j] at h1
    simpa using h1
  refine ⟨?_, hind, ?_⟩
  · intro i hi
    have h1 := dot_eq_zero_of_mem_rowSpace H1 (Z i) (hZ i) _ hi
    rw [hXZ i i] at h1
    simp at h1
  · intro x hx
    set A : Submodule (ZMod 2) (n → ZMod 2) := rowSpace H1 with hA
    set S : Submodule (ZMod 2) (n → ZMod 2) := Submodule.span (ZMod 2) (Set.range X) with hS
    set K : Submodule (ZMod 2) (n → ZMod 2) := LinearMap.ker H2.mulVecLin with hK
    have hAK : A ≤ K := by
      rw [hA, rowSpace, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, hK, LinearMap.mem_ker, mulVecLin_apply]
      funext j
      have := congrFun (congrFun hCSS i) j
      simp only [mul_apply, transpose_apply, Matrix.zero_apply] at this
      simp only [mulVec, dotProduct, Pi.zero_apply]
      rw [← this]
      apply Finset.sum_congr rfl
      intro k _
      ring
    have hSK : S ≤ K := by
      rw [hS, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, hK, LinearMap.mem_ker, mulVecLin_apply]
      exact hX i
    have hlin : LinearIndependent (ZMod 2) X := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have := hind g (by rw [hg]; exact Submodule.zero_mem _)
      rw [this]; rfl
    have hfS : Module.finrank (ZMod 2) S = Fintype.card ι := finrank_span_eq_card hlin
    have hfA : Module.finrank (ZMod 2) A = H1.rank := by
      rw [Matrix.rank_eq_finrank_span_row]; rfl
    have hfK : Module.finrank (ZMod 2) K + H2.rank = Fintype.card n := by
      have := LinearMap.finrank_range_add_finrank_ker H2.mulVecLin
      rw [Module.finrank_fintype_fun_eq_card] at this
      rw [Matrix.rank, hK, ← this, add_comm]
    have hinf : A ⊓ S = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_inf] at hv
      obtain ⟨hvA, hvS⟩ := hv
      rw [hS, Submodule.mem_span_range_iff_exists_fun] at hvS
      obtain ⟨c, rfl⟩ := hvS
      have := hind c hvA
      subst this
      simp
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq A S
    rw [hinf, finrank_bot, add_zero] at hsup
    have heq : A ⊔ S = K := by
      apply Submodule.eq_of_le_of_finrank_eq (sup_le hAK hSK)
      rw [hsup, hfS, hfA]
      omega
    have hxK : x ∈ K := by
      simp only [hK, LinearMap.mem_ker, mulVecLin_apply]
      exact hx
    rw [← heq, Submodule.mem_sup] at hxK
    obtain ⟨a, ha, s, hs, rfl⟩ := hxK
    rw [hS, Submodule.mem_span_range_iff_exists_fun] at hs
    obtain ⟨c, rfl⟩ := hs
    exact ⟨c, by simpa using ha⟩

end P2M_964ddbb6

open P2M_964ddbb6 in
theorem solution {n mX mZ ι : Type*} [Fintype n] [Fintype mX] [Fintype mZ] [Fintype ι]
    [DecidableEq ι] (HX : Matrix mX n (ZMod 2)) (HZ : Matrix mZ n (ZMod 2)) (hCSS : HX * HZᵀ = 0)
    (X Z : ι → n → ZMod 2) (h : IsCanonicalLogicalBasis HX HZ X Z) :
    IsSingleQubitLogicalBasis HX HZ X Z := by
  obtain ⟨hcard, hX, hZ, hXZ⟩ := h
  unfold cssDim at hcard
  have h1 := key HX HZ hCSS X Z hcard hX hZ hXZ
  have hCSS' : HZ * HXᵀ = 0 := by
    rw [← transpose_transpose (HZ * HXᵀ), transpose_mul, transpose_transpose, hCSS,
      transpose_zero]
  have h2 := key HZ HX hCSS' Z X (by rw [hcard]; ring) hZ hX
    (fun i j => by rw [dotProduct_comm, hXZ j i]; simp [eq_comm])
  exact ⟨h1.1, h2.1, ⟨h1.2.1, h1.2.2⟩, ⟨h2.2.1, h2.2.2⟩⟩

