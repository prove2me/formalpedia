-- Prove2me | solution 1 for ExactEmbezzlement.proposition_2_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:52:05.096631+00:00
-- url     : https://prove2.me/submissions/5e1abaae-28c7-468e-bab1-670af85500f1

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_8432bdef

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

lemma amp_eq {d : ℕ} (φ : SchmidtState d) (R T : BlockMat d H) (ψ : H) (a c : Fin d) :
    ampLeft R (ampRight T (e0ψe0 φ ψ)) a c = R a φ.zero (T c φ.zero ψ) := by
  simp only [ampLeft, ampRight, e0ψe0, tensorCHC]
  rw [Finset.sum_eq_single φ.zero]
  · rw [Finset.sum_eq_single φ.zero]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · intro b _ hb
    simp [hb]
  · simp

lemma eq_of_sums {d : ℕ} (Φ Ψ : Fin d → Fin d → H)
    (h1 : ∑ a, ∑ c, ‖Φ a c‖ ^ 2 ≤ 1) (h2 : 1 ≤ ∑ a, ∑ c, RCLike.re ⟪Φ a c, Ψ a c⟫_ℂ)
    (h3 : ∑ a, ∑ c, ‖Ψ a c‖ ^ 2 ≤ 1) :
    ∀ a c, Φ a c = Ψ a c := by
  have hsum : ∑ a, ∑ c, ‖Φ a c - Ψ a c‖ ^ 2 ≤ 0 := by
    have : ∑ a, ∑ c, ‖Φ a c - Ψ a c‖ ^ 2 = ∑ a, ∑ c, ‖Φ a c‖ ^ 2
        - 2 * ∑ a, ∑ c, RCLike.re ⟪Φ a c, Ψ a c⟫_ℂ + ∑ a, ∑ c, ‖Ψ a c‖ ^ 2 := by
      simp only [@norm_sub_sq ℂ, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this]; linarith
  have h0 : ∑ a, ∑ c, ‖Φ a c - Ψ a c‖ ^ 2 = 0 :=
    le_antisymm hsum (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun c _ => sq_nonneg _)))
  intro a c
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun c _ => sq_nonneg _))).mp h0 a (Finset.mem_univ a)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg _)).mp h1 c (Finset.mem_univ c)
  have h3 : ‖Φ a c - Ψ a c‖ = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  exact sub_eq_zero.mp (norm_eq_zero.mp h3)

lemma two_imp_three {d : ℕ} (φ : SchmidtState d) (R T : BlockMat d H) (ψ : H)
    (hRc : IsContraction R) (hTc : IsContraction T) (hψ : ‖ψ‖ = 1)
    (h2 : ∀ i, marginal ψ (R i φ.zero * T i φ.zero) = ((φ.α i : ℝ) : ℂ)) :
    ∀ i j, R i φ.zero (T j φ.zero ψ) = if i = j then ((φ.α i : ℝ) : ℂ) • ψ else 0 := by
  apply eq_of_sums (fun a c => R a φ.zero (T c φ.zero ψ))
    (fun a c => if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)
  · rw [Finset.sum_comm]
    calc ∑ c, ∑ a, ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2 ≤ ∑ c, ‖T c φ.zero ψ‖ ^ 2 :=
          Finset.sum_le_sum (fun c _ => col_sum_sq_le R hRc φ.zero _)
    _ ≤ ‖ψ‖ ^ 2 := col_sum_sq_le T hTc φ.zero ψ
    _ = 1 := by rw [hψ]; norm_num
  · have e : ∀ a c, RCLike.re ⟪R a φ.zero (T c φ.zero ψ),
        (if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)⟫_ℂ = if a = c then φ.α a ^ 2 else 0 := by
      intro a c
      by_cases hac : a = c
      · subst hac
        simp only [if_true]
        rw [inner_smul_right]
        have : ⟪R a φ.zero (T a φ.zero ψ), ψ⟫_ℂ = ((φ.α a : ℝ) : ℂ) := by
          rw [← inner_conj_symm]
          have := h2 a
          unfold marginal at this
          rw [mul_apply_eq_comp] at this
          rw [this]
          simp
        rw [this]
        simp [sq]
      · simp [hac]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [φ.sum_sq]
  · have e : ∀ a c, ‖(if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)‖ ^ 2
        = if a = c then φ.α a ^ 2 else 0 := by
      intro a c
      by_cases hac : a = c
      · subst hac
        simp only [if_true]
        rw [norm_smul, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      · simp [hac]
    simp only [e, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [φ.sum_sq]

end P2M_8432bdef

open P2M_8432bdef in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (hR : ∀ i j, R i j ∈ M) (hT : ∀ i j, T i j ∈ M.commutant)
    (hRc : IsContraction R) (hTc : IsContraction T) (hψ : ‖ψ‖ = 1) :
    (IsBipartite M φ R T ψ ↔
      ∀ i j, marginal ψ (R i φ.zero * T j φ.zero) = if i = j then ((φ.α i : ℝ) : ℂ) else 0) ∧
    ((∀ i j, marginal ψ (R i φ.zero * T j φ.zero) = if i = j then ((φ.α i : ℝ) : ℂ) else 0) ↔
      ∀ i j, R i φ.zero (T j φ.zero ψ) = if i = j then ((φ.α i : ℝ) : ℂ) • ψ else 0) := by
  have h13 : IsBipartite M φ R T ψ ↔
      ∀ i j, R i φ.zero (T j φ.zero ψ) = if i = j then ((φ.α i : ℝ) : ℂ) • ψ else 0 := by
    constructor
    · intro h i j
      have := congrFun (congrFun h.2.2.2.2.2 i) j
      rw [amp_eq] at this
      rw [this]
      rfl
    · intro h
      refine ⟨hR, hT, hRc, hTc, hψ, ?_⟩
      funext i j
      rw [amp_eq, h]
      rfl
  have h23 : (∀ i j, marginal ψ (R i φ.zero * T j φ.zero) =
      if i = j then ((φ.α i : ℝ) : ℂ) else 0) ↔
      ∀ i j, R i φ.zero (T j φ.zero ψ) = if i = j then ((φ.α i : ℝ) : ℂ) • ψ else 0 := by
    constructor
    · intro h
      apply two_imp_three φ R T ψ hRc hTc hψ
      intro i
      simpa using h i i
    · intro h i j
      unfold marginal
      rw [mul_apply_eq_comp, h i j]
      split_ifs
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
        simp
      · simp
  exact ⟨h13.trans h23.symm, h23⟩

