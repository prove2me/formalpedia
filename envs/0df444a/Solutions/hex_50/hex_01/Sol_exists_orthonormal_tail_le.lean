-- Prove2me | solution 1 for exists_orthonormal_tail_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:31.919952+00:00
-- url     : https://prove2.me/submissions/e659a508-0205-47a5-bef8-5f989666c25f

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_81.hex_a2.Thm_orthonormal_cons
public import Theorems.hex_e7.hex_61.Thm_norm_real_inv_norm_smul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem _root_.solution {A : E →L[ℂ] E} (hA : IsPosTraceClass A) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (N : ℕ) (v : Fin N → E), Orthonormal ℂ v ∧
      ∀ y, (∀ i, ⟪v i, y⟫_ℂ = 0) → RCLike.re ⟪y, A y⟫_ℂ ≤ ε * ‖y‖ ^ 2 := by
  have hfam : ∃ (N : ℕ) (v : Fin N → E), Orthonormal ℂ v ∧
      posTrace A < diagSum A v + ENNReal.ofReal ε := by
    by_cases h0 : posTrace A = 0
    · exact ⟨0, Fin.elim0, by simp [Orthonormal], by simp [h0, diagSum, hε]⟩
    have hlt : posTrace A - ENNReal.ofReal ε < posTrace A :=
      ENNReal.sub_lt_self hA.2.ne h0 (by simp [hε])
    obtain ⟨N, hN⟩ := lt_iSup_iff.1 hlt
    obtain ⟨v, hv⟩ := lt_iSup_iff.1 hN
    obtain ⟨hvo, hv'⟩ := lt_iSup_iff.1 hv
    refine ⟨N, v, hvo, ?_⟩
    have := ENNReal.lt_add_of_sub_lt_right (Or.inl hA.2.ne) hv'
    exact this
  obtain ⟨N, v, hvo, hv⟩ := hfam
  refine ⟨N, v, hvo, fun y hy => ?_⟩
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  set y' := ((‖y‖⁻¹ : ℝ) : ℂ) • y with hy'def
  have hy' : ‖y'‖ = 1 := norm_real_inv_norm_smul hy0
  have hy'v : ∀ i, ⟪v i, y'⟫_ℂ = 0 := fun i => by rw [hy'def, inner_smul_right, hy i, mul_zero]
  have hon := orthonormal_cons hvo hy' hy'v
  have hle : diagSum A v + ENNReal.ofReal (RCLike.re ⟪y', A y'⟫_ℂ) ≤ posTrace A := by
    refine le_trans ?_ (le_iSup_of_le (N + 1) (le_iSup_of_le _ (le_iSup_of_le hon le_rfl)))
    unfold diagSum
    rw [Fin.sum_univ_succ, add_comm]
    simp
  have hlt : ENNReal.ofReal (RCLike.re ⟪y', A y'⟫_ℂ) < ENNReal.ofReal ε := by
    have h1 := hle.trans_lt hv
    have hd : diagSum A v ≠ ⊤ := by
      unfold diagSum; exact ENNReal.sum_ne_top.2 fun i _ => ENNReal.ofReal_ne_top
    exact (ENNReal.add_lt_add_iff_left hd).1 h1
  have h2 : RCLike.re ⟪y', A y'⟫_ℂ < ε := by
    by_contra hc; push_neg at hc
    exact absurd hlt (not_lt.2 (ENNReal.ofReal_le_ofReal hc))
  have hscale : RCLike.re ⟪y, A y⟫_ℂ = ‖y‖ ^ 2 * RCLike.re ⟪y', A y'⟫_ℂ := by
    have hyy : y = ((‖y‖ : ℝ) : ℂ) • y' := by
      rw [hy'def, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0),
        Complex.ofReal_one, one_smul]
    conv_lhs => rw [hyy]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.re_ofReal_mul, ← pow_two]
    rfl
  rw [hscale, mul_comm ε]
  exact mul_le_mul_of_nonneg_left h2.le (by positivity)
