-- Prove2me | solution 1 for IncompatRoI.eq_E14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:41:09.885148+00:00
-- url     : https://prove2.me/submissions/8948140a-90b3-42d7-adf7-93d8eb5e4c22

import Mathlib
import Definitions.hex_c2.hex_46.Def_IncompatRoI_Examples

open scoped Matrix ComplexOrder

open IncompatRoI

private lemma projQ_mulVec (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (i : Fin n)
    (v : ((Fin n → A) × A) → ℂ) (x : Fin n → A) (r : A) :
    (projQ A n i *ᵥ v) (x, r) =
      if x i = r then (Fintype.card A : ℂ)⁻¹ * ∑ k, v (Function.update x i k, k) else 0 := by
  simp only [Matrix.mulVec, dotProduct, projQ, embedLocal, maxEntProj, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hinner : ∀ r' : A, (∑ y : Fin n → A,
      (if ∀ j, j ≠ i → x j = y j then
        (if x i = r ∧ y i = r' then (Fintype.card A : ℂ)⁻¹ else 0) else 0) * v (y, r')) =
      (if x i = r then (Fintype.card A : ℂ)⁻¹ else 0) * v (Function.update x i r', r') := by
    intro r'
    rw [Finset.sum_eq_single (Function.update x i r')]
    · have h1 : ∀ j, j ≠ i → x j = Function.update x i r' j := fun j hj => by
        rw [Function.update_of_ne hj]
      rw [if_pos h1]
      simp only [Function.update_self, and_true]
    · intro y _ hy
      by_cases hc : ∀ j, j ≠ i → x j = y j
      · by_cases hc2 : x i = r ∧ y i = r'
        · exfalso; apply hy
          funext j
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]; exact hc2.2
          · rw [Function.update_of_ne hj]; exact (hc j hj).symm
        · simp [hc, hc2]
      · simp [hc]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hinner]
  split_ifs <;> simp [Finset.mul_sum]

private lemma projQ_idem (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (i : Fin n)
    (v : ((Fin n → A) × A) → ℂ) : projQ A n i *ᵥ (projQ A n i *ᵥ v) = projQ A n i *ᵥ v := by
  funext p
  obtain ⟨x, r⟩ := p
  rw [projQ_mulVec, projQ_mulVec]
  have hk : ∀ k : A, (projQ A n i *ᵥ v) (Function.update x i k, k) =
      (Fintype.card A : ℂ)⁻¹ * ∑ l, v (Function.update x i l, l) := by
    intro k
    rw [projQ_mulVec]
    simp only [Function.update_self, if_true, Function.update_idem]
  simp only [hk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs
  · field_simp
  · rfl

private lemma projQ_cross (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (i j : Fin n)
    (hij : i ≠ j) (v : ((Fin n → A) × A) → ℂ) :
    projQ A n j *ᵥ (projQ A n i *ᵥ (projQ A n j *ᵥ v)) =
      ((Fintype.card A : ℂ)⁻¹ ^ 2) • (projQ A n j *ᵥ v) := by
  funext p
  obtain ⟨x, r⟩ := p
  rw [projQ_mulVec, Pi.smul_apply, projQ_mulVec, smul_eq_mul]
  have h2 : ∀ k : A, (projQ A n i *ᵥ (projQ A n j *ᵥ v)) (Function.update x j k, k) =
      if x i = k then (Fintype.card A : ℂ)⁻¹ ^ 2 *
        ∑ m, v (Function.update (Function.update x i k) j m, m) else 0 := by
    intro k
    rw [projQ_mulVec]
    have hxi : Function.update x j k i = x i := Function.update_of_ne hij _ _
    rw [hxi]
    split_ifs with hk
    · have h3 : ∀ l : A, (projQ A n j *ᵥ v) (Function.update (Function.update x j k) i l, l) =
          if k = l then (Fintype.card A : ℂ)⁻¹ *
            ∑ m, v (Function.update (Function.update x i k) j m, m) else 0 := by
        intro l
        rw [projQ_mulVec]
        have hj : Function.update (Function.update x j k) i l j = k := by
          rw [Function.update_of_ne hij.symm, Function.update_self]
        rw [hj]
        split_ifs with hkl
        · subst hkl
          congr 1
          apply Finset.sum_congr rfl
          intro m _
          rw [Function.update_comm hij.symm k k x, Function.update_idem]
        · rfl
      simp only [h3, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      ring
    · rfl
  simp only [h2]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true, Function.update_eq_self]
  split_ifs <;> ring

/-- The operator bound `Σ_i ‖P_i v‖² ≤ (1 + (n-1)ε)‖v‖²` for orthogonal projections with
`P_j P_i P_j = ε² P_j` (`i ≠ j`). -/
private lemma abstract_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {n : ℕ}
    (hn : 1 ≤ n) (T : Fin n → E →ₗ[ℂ] E) (hsym : ∀ i, (T i).IsSymmetric)
    (hidem : ∀ i x, T i (T i x) = T i x) (ε : ℝ) (hε : 0 ≤ ε)
    (hcross : ∀ i j, i ≠ j → ∀ x, T j (T i (T j x)) = ((ε ^ 2 : ℝ) : ℂ) • T j x) (v : E) :
    ∑ i, ‖T i v‖ ^ 2 ≤ (1 + ((n : ℝ) - 1) * ε) * ‖v‖ ^ 2 := by
  -- `‖P x‖² = Re ⟪P x, x⟫`
  have hnorm : ∀ i x, ‖T i x‖ ^ 2 = (inner ℂ (T i x) x).re := by
    intro i x
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsym i (T i x) x, hidem]
    rfl
  -- `‖P_i P_j u‖ = ε ‖P_j u‖` for `i ≠ j`
  have hcr : ∀ i j, i ≠ j → ∀ u, ‖T i (T j u)‖ ≤ ε * ‖T j u‖ := by
    intro i j hij u
    have h1 : ‖T i (T j u)‖ ^ 2 = (ε * ‖T j u‖) ^ 2 := by
      rw [hnorm i (T j u)]
      have : inner ℂ (T i (T j u)) (T j u) = ((ε ^ 2 : ℝ) : ℂ) * inner ℂ (T j u) (T j u) := by
        calc inner ℂ (T i (T j u)) (T j u) = inner ℂ (T i (T j u)) (T j (T j u)) := by rw [hidem]
          _ = inner ℂ (T j (T i (T j u))) (T j u) := (hsym j _ _).symm
          _ = ((ε ^ 2 : ℝ) : ℂ) * inner ℂ (T j u) (T j u) := by
              rw [hcross i j hij u, inner_smul_left]
              simp
      have hn2 : ‖T j u‖ ^ 2 = (inner ℂ (T j u) (T j u)).re := norm_sq_eq_re_inner (𝕜 := ℂ) (T j u)
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hn2]
      ring
    have h2 : 0 ≤ ε * ‖T j u‖ := mul_nonneg hε (norm_nonneg _)
    exact ((pow_left_inj₀ (norm_nonneg _) h2 two_ne_zero).1 h1).le
  set a : Fin n → ℝ := fun i => ‖T i v‖ with ha
  set X : ℝ := ∑ i, a i ^ 2 with hX
  set W : E := ∑ i, T i v with hW
  -- (1) `X ≤ ‖W‖ ‖v‖`
  have h1 : X ≤ ‖W‖ * ‖v‖ := by
    have hXW : X = (inner ℂ W v).re := by
      rw [hX, hW, sum_inner, Complex.re_sum]
      exact Finset.sum_congr rfl (fun i _ => hnorm i v)
    rw [hXW]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm W v)
  -- (2) `‖W‖² ≤ (1 + (n-1)ε) X`
  have hterm : ∀ i j, (inner ℂ (T i v) (T j v)).re ≤
      ε * (a i * a j) + (if i = j then (1 - ε) * a i ^ 2 else 0) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, show (inner ℂ (T i v) (T i v)).re = ‖T i v‖ ^ 2 from
        (norm_sq_eq_re_inner (𝕜 := ℂ) (T i v)).symm]
      simp only [ha]
      nlinarith
    · rw [if_neg hij, add_zero]
      have : inner ℂ (T i v) (T j v) = inner ℂ (T i v) (T i (T j v)) := by
        conv_lhs => rw [← hidem i v]
        exact hsym i (T i v) (T j v)
      rw [this]
      calc (inner ℂ (T i v) (T i (T j v))).re ≤ ‖inner ℂ (T i v) (T i (T j v))‖ :=
            Complex.re_le_norm _
        _ ≤ ‖T i v‖ * ‖T i (T j v)‖ := norm_inner_le_norm _ _
        _ ≤ ‖T i v‖ * (ε * ‖T j v‖) := by
            gcongr
            exact hcr i j hij v
        _ = ε * (a i * a j) := by simp only [ha]; ring
  have hW2 : ‖W‖ ^ 2 ≤ ε * (∑ i, a i) ^ 2 + (1 - ε) * X := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hW, sum_inner]
    show (∑ i, inner ℂ (T i v) (∑ j, T j v)).re ≤ _
    rw [Complex.re_sum]
    calc ∑ i, (inner ℂ (T i v) (∑ j, T j v)).re
        = ∑ i, ∑ j, (inner ℂ (T i v) (T j v)).re := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [inner_sum, Complex.re_sum]
      _ ≤ ∑ i, ∑ j, (ε * (a i * a j) + (if i = j then (1 - ε) * a i ^ 2 else 0)) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))
      _ = ε * (∑ i, a i) ^ 2 + (1 - ε) * X := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, hX]
          rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Finset.mul_sum]
  have hCS : (∑ i, a i) ^ 2 ≤ n * X := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    simpa [hX] using this
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hW3 : ‖W‖ ^ 2 ≤ (1 + ((n : ℝ) - 1) * ε) * X := by nlinarith
  -- (3) conclude
  have hc0 : 0 ≤ 1 + ((n : ℝ) - 1) * ε := by nlinarith
  rcases eq_or_lt_of_le hX0 with hX0' | hXpos
  · rw [← hX0']; positivity
  · have h4 : X ^ 2 ≤ (1 + ((n : ℝ) - 1) * ε) * X * ‖v‖ ^ 2 := by
      calc X ^ 2 ≤ (‖W‖ * ‖v‖) ^ 2 := pow_le_pow_left₀ hX0 h1 2
        _ = ‖W‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ (1 + ((n : ℝ) - 1) * ε) * X * ‖v‖ ^ 2 := by gcongr
    have : X * X ≤ X * ((1 + ((n : ℝ) - 1) * ε) * ‖v‖ ^ 2) := by nlinarith
    exact le_of_mul_le_mul_left this hXpos

private lemma projQ_herm (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (i : Fin n) :
    (projQ A n i).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, projQ, embedLocal, maxEntProj, Matrix.of_apply]
  by_cases h1 : ∀ j, j ≠ i → q.1 j = p.1 j
  · have h1' : ∀ j, j ≠ i → p.1 j = q.1 j := fun j hj => (h1 j hj).symm
    rw [if_pos h1, if_pos h1']
    by_cases h2 : q.1 i = q.2 ∧ p.1 i = p.2
    · rw [if_pos h2, if_pos ⟨h2.2, h2.1⟩]
      simp
    · rw [if_neg h2, if_neg (fun h => h2 ⟨h.2, h.1⟩)]
      simp
  · have h1' : ¬ ∀ j, j ≠ i → p.1 j = q.1 j := fun h => h1 (fun j hj => (h j hj).symm)
    rw [if_neg h1, if_neg h1']
    simp

theorem solution (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (n : ℕ) (hn : 1 ≤ n) :
    ((((1 + ((n : ℝ) - 1) / (Fintype.card A : ℝ)) : ℝ) : ℂ) •
        (1 : Matrix (((j : Fin n) → (fun _ : Fin n => A) j) × A)
          (((j : Fin n) → (fun _ : Fin n => A) j) × A) ℂ) -
      ∑ i, projQ A n i).PosSemidef := by
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  set c : ℝ := 1 + ((n : ℝ) - 1) / (Fintype.card A : ℝ) with hc
  set T : Fin n → EuclideanSpace ℂ ((Fin n → A) × A) →ₗ[ℂ] EuclideanSpace ℂ ((Fin n → A) × A) :=
    fun i => Matrix.toEuclideanLin (projQ A n i) with hT
  have hTapp : ∀ i x, WithLp.ofLp (T i x) = projQ A n i *ᵥ WithLp.ofLp x := fun i x => rfl
  have hsym : ∀ i, (T i).IsSymmetric := fun i =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (projQ_herm A n i)
  have hidem : ∀ i x, T i (T i x) = T i x := by
    intro i x
    apply WithLp.ofLp_injective
    rw [hTapp, hTapp, projQ_idem]
  have hcross : ∀ i j, i ≠ j → ∀ x,
      T j (T i (T j x)) = ((((Fintype.card A : ℝ)⁻¹) ^ 2 : ℝ) : ℂ) • T j x := by
    intro i j hij x
    apply WithLp.ofLp_injective
    rw [hTapp, hTapp, hTapp, projQ_cross A n i j hij, WithLp.ofLp_smul, hTapp]
    push_cast
    rfl
  have hbound := fun x => abstract_bound hn T hsym hidem ((Fintype.card A : ℝ)⁻¹)
    (inv_nonneg.mpr hd.le) hcross x
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.isSymmetric_toEuclideanLin_iff]
    apply Matrix.IsHermitian.sub
    · ext p q
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · show (∑ i, projQ A n i)ᴴ = ∑ i, projQ A n i
      rw [Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl (fun i _ => projQ_herm A n i)
  · intro x
    have hMx : Matrix.toEuclideanLin ((((c : ℝ) : ℂ)) •
        (1 : Matrix (((j : Fin n) → (fun _ : Fin n => A) j) × A)
          (((j : Fin n) → (fun _ : Fin n => A) j) × A) ℂ) - ∑ i, projQ A n i) x =
        ((c : ℝ) : ℂ) • x - ∑ i, T i x := by
      apply WithLp.ofLp_injective
      simp only [map_sub, map_smul, map_sum, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.sum_apply, Matrix.toLpLin_one, LinearMap.id_apply, hT]
    rw [hMx, inner_sub_left, inner_smul_left, sum_inner]
    change 0 ≤ (starRingEnd ℂ ((c : ℝ) : ℂ) * inner ℂ x x - ∑ i, inner ℂ (T i x) x).re
    rw [Complex.sub_re, Complex.re_sum, Complex.conj_ofReal, Complex.re_ofReal_mul]
    have hnorm : ∀ i, (inner ℂ (T i x) x).re = ‖T i x‖ ^ 2 := by
      intro i
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), ← hsym i (T i x) x, hidem]
      rfl
    simp only [hnorm]
    have hxx : (inner ℂ x x).re = ‖x‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) x).symm
    rw [hxx]
    have hb := hbound x
    have : (1 + ((n : ℝ) - 1) * (Fintype.card A : ℝ)⁻¹) = c := by
      rw [hc]; ring
    rw [this] at hb
    linarith
