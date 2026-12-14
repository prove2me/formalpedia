-- Prove2me | solution 1 for ExactEmbezzlement.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:56:36.991948+00:00
-- url     : https://prove2.me/submissions/0d923f62-6ddf-4b7a-ac1f-853047ac4d3c

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_7be7f136

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma blockOp_apply {d : ℕ} (R : BlockMat d H) (x : PiLp 2 (fun _ : Fin d => H)) (i : Fin d) :
    blockOp R x i = ∑ j, R i j (x j) := by
  simp [blockOp]

lemma blockOp_single {d : ℕ} (R : BlockMat d H) (j : Fin d) (x : H) (i : Fin d) :
    blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x) i = R i j x := by
  rw [blockOp_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma norm_blockOp_single_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d)
    (x : H) : ‖blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x)‖ ≤ ‖x‖ := by
  calc ‖blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x)‖
      ≤ ‖blockOp R‖ * ‖PiLp.single (β := fun _ : Fin d => H) 2 j x‖ :=
        ContinuousLinearMap.le_opNorm _ _
  _ ≤ 1 * ‖x‖ := by
        rw [PiLp.norm_single 2 (fun _ : Fin d => H) j x]
        exact mul_le_mul_of_nonneg_right hR (norm_nonneg _)
  _ = ‖x‖ := one_mul _

lemma col_sum_sq_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (x : H) :
    ∑ i, ‖R i j x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have h1 := norm_blockOp_single_le R hR j x
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => H)
    (blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x))
  simp only [blockOp_single] at h2
  rw [← h2]
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

lemma col_inner_le {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (x y : H) :
    ‖∑ i, ⟪R i j x, R i j y⟫_ℂ‖ ≤ ‖x‖ * ‖y‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j x))
    (blockOp R (PiLp.single (β := fun _ : Fin d => H) 2 j y))
  rw [PiLp.inner_apply] at h
  simp only [blockOp_single] at h
  refine h.trans ?_
  exact mul_le_mul (norm_blockOp_single_le R hR j x) (norm_blockOp_single_le R hR j y)
    (norm_nonneg _) (norm_nonneg _)

lemma norm_inner_self' (u : H) : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

variable [CompleteSpace H]

lemma col_iso {d : ℕ} (R : BlockMat d H) (hR : IsContraction R) (j : Fin d) (x : H)
    (hx : ‖x‖ ^ 2 ≤ ∑ i, ‖R i j x‖ ^ 2) :
    ∑ i, (star (R i j)) (R i j x) = x := by
  set u := ∑ i, (star (R i j)) (R i j x) with hu
  have heq : ∑ i, ‖R i j x‖ ^ 2 = ‖x‖ ^ 2 := le_antisymm (col_sum_sq_le R hR j x) hx
  have hux : RCLike.re ⟪u, x⟫_ℂ = ‖x‖ ^ 2 := by
    rw [hu, sum_inner]
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [map_sum]
    simp only [inner_self_eq_norm_sq]
    exact heq
  have huu' : ⟪u, u⟫_ℂ = ∑ i, ⟪R i j x, R i j u⟫_ℂ := by
    have : ⟪∑ i, (star (R i j)) (R i j x), u⟫_ℂ = ∑ i, ⟪R i j x, R i j u⟫_ℂ := by
      rw [sum_inner]
      simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    rw [← this]
  have huu : ‖u‖ ≤ ‖x‖ := by
    have h2 := col_inner_le R hR j x u
    rw [← huu', norm_inner_self'] at h2
    nlinarith [norm_nonneg u, norm_nonneg x]
  have hsq : ‖u - x‖ ^ 2 ≤ 0 := by
    rw [@norm_sub_sq ℂ, hux]
    nlinarith [norm_nonneg u, norm_nonneg x]
  have h0 : ‖u - x‖ = 0 := by
    nlinarith [norm_nonneg (u - x)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)


omit [CompleteSpace H] in
lemma alpha_sq_lt_one {d : ℕ} (φ : SchmidtState d) (k : Fin d) : φ.α k ^ 2 < 1 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin d, j ≠ k := by
    by_contra hcon
    push Not at hcon
    have h1 : Fintype.card (Fin d) ≤ 1 :=
      Fintype.card_le_one_iff.mpr (fun a b => (hcon a).trans (hcon b).symm)
    rw [Fintype.card_fin] at h1
    have := φ.two_le
    omega
  have h1 : φ.α k ^ 2 + φ.α j ^ 2 ≤ ∑ i, φ.α i ^ 2 := by
    have : ∑ i ∈ ({k, j} : Finset (Fin d)), φ.α i ^ 2 = φ.α k ^ 2 + φ.α j ^ 2 :=
      Finset.sum_pair (Ne.symm hj)
    rw [← this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg _)
  have h2 : 0 < φ.α j ^ 2 := by have := φ.pos j; positivity
  rw [φ.sum_sq] at h1
  linarith

omit [CompleteSpace H] in
lemma list_prod_lt_one {d : ℕ} (φ : SchmidtState d) (μ : List (Fin d)) (hμ : μ ≠ []) :
    (μ.map (fun k => φ.α k ^ 2)).prod < 1 := by
  have hle : ∀ ν : List (Fin d), 0 ≤ (ν.map (fun k => φ.α k ^ 2)).prod ∧
      (ν.map (fun k => φ.α k ^ 2)).prod ≤ 1 := by
    intro ν
    induction ν with
    | nil => simp
    | cons k ν ih =>
      simp only [List.map_cons, List.prod_cons]
      constructor
      · exact mul_nonneg (sq_nonneg _) ih.1
      · calc φ.α k ^ 2 * (ν.map (fun k => φ.α k ^ 2)).prod ≤ 1 * 1 :=
            mul_le_mul (alpha_sq_lt_one φ k).le ih.2 ih.1 zero_le_one
        _ = 1 := one_mul 1
  obtain ⟨k, ν, rfl⟩ := List.exists_cons_of_ne_nil hμ
  simp only [List.map_cons, List.prod_cons]
  calc φ.α k ^ 2 * (ν.map (fun k => φ.α k ^ 2)).prod ≤ φ.α k ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (hle ν).2 (sq_nonneg _)
  _ < 1 := by rw [mul_one]; exact alpha_sq_lt_one φ k

end P2M_7be7f136

open P2M_7be7f136 in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (h : IsMonopartite M φ R ψ) (μ : List (Fin d)) (hμ : μ ≠ []) :
    marginal ψ (wordProd (fun i => R i φ.zero) μ) = 0 := by
  obtain ⟨hR, hRc, hψ, hX⟩ := h
  have hR' : ∀ i j, R i j ∈ M := fun i j => hR i j
  have hX' : ∀ X ∈ M, ∀ i j, marginal ψ (star (R i φ.zero) * X * R j φ.zero) =
      if i = j then ((φ.α i ^ 2 : ℝ) : ℂ) * marginal ψ X else 0 := fun X hXM => hX X hXM
  -- Step 1: ‖R_{i0} ψ‖² = α_i²
  have hnorm : ∀ i, ‖R i φ.zero ψ‖ ^ 2 = φ.α i ^ 2 := by
    intro i
    have h1 := hX' 1 (one_mem M) i i
    rw [if_pos rfl] at h1
    have e : marginal ψ (star (R i φ.zero) * 1 * R i φ.zero) = ((‖R i φ.zero ψ‖ ^ 2 : ℝ) : ℂ) := by
      unfold marginal
      rw [mul_one, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have e' : marginal ψ 1 = 1 := by
      unfold marginal
      rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, hψ]
      simp
    rw [e, e', mul_one] at h1
    exact_mod_cast h1
  -- Step 2: Σ_i R_{i0}^* R_{i0} ψ = ψ
  have hiso : ∑ i, (star (R i φ.zero)) (R i φ.zero ψ) = ψ := by
    apply col_iso R hRc φ.zero ψ
    rw [hψ, Finset.sum_congr rfl (fun i _ => hnorm i), φ.sum_sq]
    norm_num
  -- Step 3: ω(Y R_k) = α_k² ω(R_k Y) for Y ∈ M
  have hstep : ∀ Y ∈ M, ∀ k, marginal ψ (Y * R k φ.zero) =
      ((φ.α k ^ 2 : ℝ) : ℂ) * marginal ψ (R k φ.zero * Y) := by
    intro Y hY k
    have e1 : marginal ψ (Y * R k φ.zero) =
        ∑ i, marginal ψ (star (R i φ.zero) * (R i φ.zero * Y) * R k φ.zero) := by
      unfold marginal
      calc ⟪ψ, (Y * R k φ.zero) ψ⟫_ℂ
          = ⟪∑ i, (star (R i φ.zero)) (R i φ.zero ψ), (Y * R k φ.zero) ψ⟫_ℂ := by rw [hiso]
      _ = ∑ i, ⟪ψ, (star (R i φ.zero) * (R i φ.zero * Y) * R k φ.zero) ψ⟫_ℂ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    rw [e1]
    simp only [hX' _ (mul_mem (hR' _ _) hY)]
    rw [Finset.sum_ite_eq']
    simp
  -- Step 4: cyclic rotation of words
  have hword_mem : ∀ ν : List (Fin d), wordProd (fun i => R i φ.zero) ν ∈ M := by
    intro ν
    unfold wordProd
    apply list_prod_mem
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hR' i φ.zero
  have hcyc : ∀ κ ν : List (Fin d), marginal ψ (wordProd (fun i => R i φ.zero) (κ ++ ν)) *
      (((κ.map (fun k => φ.α k ^ 2)).prod : ℝ) : ℂ) =
      marginal ψ (wordProd (fun i => R i φ.zero) (ν ++ κ)) := by
    intro κ
    induction κ with
    | nil => intro ν; simp
    | cons k κ ih =>
      intro ν
      have ih' := ih (ν ++ [k])
      have hW := hstep (wordProd (fun i => R i φ.zero) (κ ++ ν)) (hword_mem _) k
      have e2 : wordProd (fun i => R i φ.zero) (k :: κ ++ ν) =
          R k φ.zero * wordProd (fun i => R i φ.zero) (κ ++ ν) := by
        simp [wordProd]
      have e3 : wordProd (fun i => R i φ.zero) (κ ++ (ν ++ [k])) =
          wordProd (fun i => R i φ.zero) (κ ++ ν) * R k φ.zero := by
        simp [wordProd, List.prod_append, mul_assoc]
      have e4 : ν ++ [k] ++ κ = ν ++ k :: κ := by simp
      rw [e2, List.map_cons, List.prod_cons, Complex.ofReal_mul, ← e4, ← ih', e3, hW]
      ring
  have hfix := hcyc μ []
  simp only [List.append_nil, List.nil_append] at hfix
  have hr := list_prod_lt_one φ μ hμ
  have hne : (((μ.map (fun k => φ.α k ^ 2)).prod : ℝ) : ℂ) ≠ 1 := by
    intro heq
    have := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.one_re] at this
    linarith
  have h0 : marginal ψ (wordProd (fun i => R i φ.zero) μ) *
      ((((μ.map (fun k => φ.α k ^ 2)).prod : ℝ) : ℂ) - 1) = 0 := by
    rw [mul_sub, mul_one, hfix, sub_self]
  rcases mul_eq_zero.mp h0 with h | h
  · exact h
  · exact absurd (sub_eq_zero.mp h) hne

