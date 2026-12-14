-- Prove2me | solution 1 for ExactEmbezzlement.corollary_2_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:54:18.125524+00:00
-- url     : https://prove2.me/submissions/41053017-6036-4015-a01e-c2c17503332a

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol

open scoped InnerProductSpace

open ExactEmbezzlement

namespace P2M_6ec36cf2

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

omit [CompleteSpace H] in
lemma sum_sq_delta {d : ℕ} (φ : SchmidtState d) (ψ : H) (hψ : ‖ψ‖ = 1) :
    ∑ c, ∑ a, ‖(if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)‖ ^ 2 = 1 := by
  have e : ∀ a c, ‖(if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)‖ ^ 2
      = if a = c then φ.α a ^ 2 else 0 := by
    intro a c
    by_cases hac : a = c
    · subst hac
      simp only [if_true]
      rw [norm_smul, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · simp [hac]
  simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [φ.sum_sq]

lemma core {d : ℕ} (φ : SchmidtState d) (A B : Fin d → (H →L[ℂ] H)) (ψ : H)
    (hAB : ∀ a c, A a (B c ψ) = if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0)
    (hB : ∑ c, (star (B c)) (B c ψ) = ψ)
    (X : BlockMat d H)
    (hcomm : ∀ a b c, B c * (star (A a) * X a b * A b) = (star (A a) * X a b * A b) * B c) :
    marginal ψ (∑ a, ∑ b, star (A a) * X a b * A b) =
        ∑ k, ((φ.α k ^ 2 : ℝ) : ℂ) * marginal ψ (X k k) := by
  have hexp : ∀ Z : H →L[ℂ] H, (∀ c, B c * Z = Z * B c) →
      marginal ψ Z = ∑ c, ⟪B c ψ, Z (B c ψ)⟫_ℂ := by
    intro Z hZ
    unfold marginal
    calc ⟪ψ, Z ψ⟫_ℂ = ⟪∑ c, (star (B c)) (B c ψ), Z ψ⟫_ℂ := by rw [hB]
    _ = ∑ c, ⟪B c ψ, B c (Z ψ)⟫_ℂ := by
        rw [sum_inner]
        simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    _ = ∑ c, ⟪B c ψ, Z (B c ψ)⟫_ℂ := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [← mul_apply_eq_comp, hZ c, mul_apply_eq_comp]
  have hterm : ∀ a b, marginal ψ (star (A a) * X a b * A b) =
      if a = b then ((φ.α a ^ 2 : ℝ) : ℂ) * marginal ψ (X a a) else 0 := by
    intro a b
    rw [hexp _ (fun c => hcomm a b c)]
    have e1 : ∀ c, ⟪B c ψ, (star (A a) * X a b * A b) (B c ψ)⟫_ℂ =
        ⟪A a (B c ψ), X a b (A b (B c ψ))⟫_ℂ := by
      intro c
      simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    simp only [e1, hAB]
    rw [Finset.sum_eq_single a]
    · by_cases hab : a = b
      · subst hab
        simp only [if_true]
        rw [map_smul, inner_smul_left, inner_smul_right]
        unfold marginal
        simp [sq]
        ring
      · simp [hab, Ne.symm hab]
    · intro c _ hca
      simp [Ne.symm hca]
    · simp
  have hlin : marginal ψ (∑ a, ∑ b, star (A a) * X a b * A b) =
      ∑ a, ∑ b, marginal ψ (star (A a) * X a b * A b) := by
    unfold marginal
    simp only [sum_apply, inner_sum]
  rw [hlin]
  simp only [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

end P2M_6ec36cf2

open P2M_6ec36cf2 in
theorem solution {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R T : BlockMat d H) (ψ : H) (h : IsBipartite M φ R T ψ) :
    (IsUnitaryBlock R → ∀ X : BlockMat d H, (∀ a b, X a b ∈ M) →
      marginal ψ (∑ a, ∑ b, star (R a φ.zero) * X a b * R b φ.zero) =
        ∑ k, ((φ.α k ^ 2 : ℝ) : ℂ) * marginal ψ (X k k)) ∧
    (IsUnitaryBlock T → ∀ Y : BlockMat d H, (∀ a b, Y a b ∈ M.commutant) →
      marginal ψ (∑ a, ∑ b, star (T a φ.zero) * Y a b * T b φ.zero) =
        ∑ k, ((φ.α k ^ 2 : ℝ) : ℂ) * marginal ψ (Y k k)) := by
  obtain ⟨hR, hT, hRc, hTc, hψ, heq⟩ := h
  have hR' : ∀ i j, R i j ∈ M := fun i j => hR i j
  have hT' : ∀ i j, T i j ∈ M.commutant := fun i j => hT i j
  have h3 : ∀ a c, R a φ.zero (T c φ.zero ψ) = if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
    intro a c
    have := congrFun (congrFun heq a) c
    rw [amp_eq] at this
    rw [this]
    rfl
  have hRT : ∀ a c, R a φ.zero * T c φ.zero = T c φ.zero * R a φ.zero := by
    intro a c
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hT' c φ.zero)) _ (hR' a φ.zero)
  constructor
  · intro _ X hX
    have hB : ∑ c, (star (T c φ.zero)) (T c φ.zero ψ) = ψ := by
      apply col_iso T hTc φ.zero ψ
      calc ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
      _ = ∑ c, ∑ a, ‖R a φ.zero (T c φ.zero ψ)‖ ^ 2 := by
          simp only [h3]
          rw [sum_sq_delta φ ψ hψ]
      _ ≤ ∑ c, ‖T c φ.zero ψ‖ ^ 2 :=
          Finset.sum_le_sum (fun c _ => col_sum_sq_le R hRc φ.zero _)
    apply core φ (fun a => R a φ.zero) (fun c => T c φ.zero) ψ h3 hB X
    intro a b c
    have hZ : star (R a φ.zero) * X a b * R b φ.zero ∈ M :=
      mul_mem (mul_mem (star_mem (hR' a φ.zero)) (hX a b)) (hR' b φ.zero)
    exact ((VonNeumannAlgebra.mem_commutant_iff.mp (hT' c φ.zero)) _ hZ).symm
  · intro _ Y hY
    have hTR : ∀ a c, T a φ.zero (R c φ.zero ψ) =
        if a = c then ((φ.α a : ℝ) : ℂ) • ψ else 0 := by
      intro a c
      rw [← mul_apply_eq_comp, ← hRT c a, mul_apply_eq_comp, h3 c a]
      by_cases hac : a = c
      · subst hac
        simp
      · simp [hac, Ne.symm hac]
    have hB : ∑ c, (star (R c φ.zero)) (R c φ.zero ψ) = ψ := by
      apply col_iso R hRc φ.zero ψ
      calc ‖ψ‖ ^ 2 = 1 := by rw [hψ]; norm_num
      _ = ∑ c, ∑ a, ‖T a φ.zero (R c φ.zero ψ)‖ ^ 2 := by
          simp only [hTR]
          rw [sum_sq_delta φ ψ hψ]
      _ ≤ ∑ c, ‖R c φ.zero ψ‖ ^ 2 :=
          Finset.sum_le_sum (fun c _ => col_sum_sq_le T hTc φ.zero _)
    apply core φ (fun a => T a φ.zero) (fun c => R c φ.zero) ψ hTR hB Y
    intro a b c
    have hZ : star (T a φ.zero) * Y a b * T b φ.zero ∈ M.commutant :=
      mul_mem (mul_mem (star_mem (hT' a φ.zero)) (hY a b)) (hT' b φ.zero)
    exact (VonNeumannAlgebra.mem_commutant_iff.mp hZ) _ (hR' c φ.zero)

