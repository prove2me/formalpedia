-- Prove2me | solution 1 for QaryBPQM.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:57:28.192705+00:00
-- url     : https://prove2.me/submissions/6432f41d-bbec-4b68-8e21-8d7012cc1fff

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining
import Definitions.hex_cd.hex_bf.Def_QaryBPQM_Unitaries
import Theorems.hex_47.hex_86.Thm_QaryBPQM_heralded_holevo
import Theorems.hex_bf.hex_18.Thm_QaryBPQM_lemma_13
import Theorems.hex_28.hex_7e.Thm_QaryBPQM_lemma_23

open QaryBPQM
open Finset
open scoped Kronecker Matrix InnerProductSpace ComplexConjugate

namespace L26

/-- The entropy of a Hermitian matrix as a sum over the roots of its characteristic polynomial. -/
lemma vn_roots {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    FuchsThesis.Holevo.vnEntropy H =
      (H.charpoly.roots.map (fun z : ℂ => Real.negMulLog z.re)).sum := by
  unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
  rw [dif_pos hH, hH.roots_charpoly_eq_eigenvalues, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- The entropy is invariant under relabelling the basis. -/
lemma vn_submatrix {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    (M : Matrix n n ℂ) (e : m ≃ n) :
    FuchsThesis.Holevo.vnEntropy (M.submatrix e e) = FuchsThesis.Holevo.vnEntropy M := by
  by_cases hM : M.IsHermitian
  · have hM' : (M.submatrix e e).IsHermitian := hM.submatrix e
    have hcp : (M.submatrix e e).charpoly = M.charpoly := by
      have := Matrix.charpoly_reindex e.symm M
      simpa [Matrix.reindex_apply] using this
    rw [vn_roots _ hM', vn_roots _ hM, hcp]
  · have hM' : ¬ (M.submatrix e e).IsHermitian := fun h => hM (by
      have := h.submatrix e.symm
      simpa using this)
    unfold FuchsThesis.Holevo.vnEntropy FuchsThesis.Holevo.eigval
    rw [dif_neg hM, dif_neg hM']
    simp

lemma holevo_submatrix {q : ℕ} [NeZero q] {n m : Type} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (W : ZMod q → Matrix n n ℂ) (e : m ≃ n) :
    holevo (fun u => (W u).submatrix e e) = holevo W := by
  unfold holevo
  have h : (1 / (q : ℂ)) • ∑ u, (W u).submatrix e e = ((1 / (q : ℂ)) • ∑ u, W u).submatrix e e := by
    ext i j
    simp [Matrix.sum_apply]
  rw [h, vn_submatrix]
  simp_rw [vn_submatrix]

lemma herald_block {q : ℕ} {κ X : Type} [Fintype κ] [Fintype X] [DecidableEq X] (p : X → ℝ)
    (ψ : X → ZMod q → EuclideanSpace ℂ κ) (j : ZMod q) :
    heraldOut p ψ j = Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • pureDM (ψ x j)) := by
  ext ⟨i, y⟩ ⟨i', y'⟩
  rw [Matrix.blockDiagonal_apply']
  simp only [heraldOut, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    Matrix.single_apply, smul_eq_mul]
  by_cases h : y = y'
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single y]
    · simp
    · intro z _ hz
      simp [hz]
    · intro h
      exact absurd (Finset.mem_univ y) h
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz : z = y
    · subst hz
      simp [h]
    · simp [hz]

end L26

open L26 in
/-- arXiv:2601.21330v1, Lemma 26: Holevo information of bit-node combined heralded mixtures. -/
theorem solution {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {κ₁ κ₂ X₁ X₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (p₁ : X₁ → ℝ) (ψ₁ : X₁ → ZMod q → EuclideanSpace ℂ κ₁)
    (p₂ : X₂ → ℝ) (ψ₂ : X₂ → ZMod q → EuclideanSpace ℂ κ₂)
    (hH₁ : IsHeraldedSymMix p₁ ψ₁) (hH₂ : IsHeraldedSymMix p₂ ψ₂)
    (lam₁ : X₁ → ZMod q → ℝ) (lam₂ : X₂ → ZMod q → ℝ)
    (hlam₁ : ∀ x, HasEigenList (ψ₁ x) (lam₁ x)) (hlam₂ : ∀ x, HasEigenList (ψ₂ x) (lam₂ x)) :
    holevo (bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) =
      ∑ x₁ : X₁, ∑ x₂ : X₂,
        p₁ x₁ * p₂ x₂ * shannon (cconv (normEigen (lam₁ x₁)) (normEigen (lam₂ x₂))) := by
  obtain ⟨⟨hp₁0, hp₁1⟩, hs₁⟩ := hH₁
  obtain ⟨⟨hp₂0, hp₂1⟩, hs₂⟩ := hH₂
  -- the shuffle of tensor factors
  let e : (κ₁ × κ₂) × (X₁ × X₂) ≃ (κ₁ × X₁) × (κ₂ × X₂) :=
    { toFun := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
      invFun := fun z => ((z.1.1, z.2.1), (z.1.2, z.2.2))
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  let p : X₁ × X₂ → ℝ := fun x => p₁ x.1 * p₂ x.2
  let ψ : X₁ × X₂ → ZMod q → EuclideanSpace ℂ (κ₁ × κ₂) :=
    fun x u => tensorVec (ψ₁ x.1 u) (ψ₂ x.2 u)
  have hcomb : ∀ l, (bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) l).submatrix e e =
      heraldOut p ψ l := by
    intro l
    ext ⟨⟨a, b⟩, ⟨x, y⟩⟩ ⟨⟨a', b'⟩, ⟨x', y'⟩⟩
    simp only [bitComb]
    rw [herald_block, herald_block, herald_block]
    simp only [Matrix.submatrix_apply, Matrix.kronecker_apply, e, Equiv.coe_fn_mk,
      Matrix.blockDiagonal_apply', Matrix.smul_apply, smul_eq_mul]
    by_cases h1 : x = x'
    · subst h1
      by_cases h2 : y = y'
      · subst h2
        simp only [if_true, p, ψ, pureDM, tensorVec, PiLp.toLp_apply, map_mul]
        push_cast
        ring
      · have : ¬ ((x, y) = (x, y')) := fun h => h2 (Prod.mk.inj h).2
        rw [if_neg h2, if_neg this, mul_zero]
    · have : ¬ ((x, y) = (x', y')) := fun h => h1 (Prod.mk.inj h).1
      rw [if_neg h1, if_neg this, zero_mul]
  have hW : bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂) =
      fun l => ((heraldOut p ψ l).submatrix e.symm e.symm) := by
    funext l
    rw [← hcomb l]
    ext i j
    simp
  have hmix : IsHeraldedSymMix p ψ := by
    refine ⟨⟨fun x => mul_nonneg (hp₁0 _) (hp₂0 _), ?_⟩, fun x => ?_⟩
    · simp only [p]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hp₂1, mul_one, hp₁1]
    · exact (QaryBPQM.lemma_13 hq (ψ₁ x.1) (ψ₂ x.2) (lam₁ x.1) (lam₂ x.2) (hs₁ x.1) (hs₂ x.2)
        (hlam₁ x.1) (hlam₂ x.2)).2.1
  rw [hW, holevo_submatrix (fun l => heraldOut p ψ l) e.symm,
    QaryBPQM.heralded_holevo hq p ψ hmix, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
  have h13 := (QaryBPQM.lemma_13 hq (ψ₁ x₁) (ψ₂ x₂) (lam₁ x₁) (lam₂ x₂) (hs₁ x₁) (hs₂ x₂)
    (hlam₁ x₁) (hlam₂ x₂)).1
  have h23 := QaryBPQM.lemma_23 hq (ψ₁ x₁) (ψ₂ x₂) (lam₁ x₁) (lam₂ x₂) (hs₁ x₁) (hs₂ x₂)
    (hlam₁ x₁) (hlam₂ x₂)
  rw [h13] at h23
  simp only [p, ψ]
  rw [h23]
