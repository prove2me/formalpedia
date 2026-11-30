-- Prove2me | solution 1 for SublinearPauli.Fidelity.density_argmax
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:08:12.202615+00:00
-- url     : https://prove2.me/submissions/fedc2e9f-b171-453b-af49-8cc8f5c52d9d

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear SublinearPauli.Fidelity
open scoped ComplexOrder Matrix

lemma lsAux_entry {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ)
    (h : σ.PosSemidef) (a b : n) :
    Complex.normSq (σ a b) ≤ (σ a a).re * (σ b b).re := by
  have hs := (h.submatrix ![a, b]).det_nonneg
  rw [Matrix.det_fin_two] at hs
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hs
  have hH := h.1
  have hba : σ b a = starRingEnd ℂ (σ a b) := by
    have := congrFun (congrFun hH b) a
    simp only [Matrix.conjTranspose_apply] at this
    rw [← this]; simp
  have haa : (σ a a).im = 0 := by
    have := congrFun (congrFun hH a) a
    simp only [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have hbb : (σ b b).im = 0 := by
    have := congrFun (congrFun hH b) b
    simp only [Matrix.conjTranspose_apply] at this
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  rw [hba, Complex.mul_conj] at hs
  have := (Complex.le_def.1 hs).1
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, haa, hbb, mul_zero, sub_zero,
    Complex.ofReal_re] at this
  linarith

lemma lsAux_entry_le_one {N : ℕ} (ρ : Op N) (h : WildeQIT.IsDensityOperator ρ) (a b : Bits N) :
    ‖ρ a b‖ ≤ 1 := by
  have hd : ∀ c, 0 ≤ (ρ c c).re := fun c => (Complex.le_def.1 (h.1.diag_nonneg (i := c))).1
  have htr : ∑ c, (ρ c c).re = 1 := by
    have := congrArg Complex.re h.2
    simpa [Matrix.trace, Complex.re_sum] using this
  have hle : ∀ c, (ρ c c).re ≤ 1 := fun c => by
    rw [← htr]
    exact Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ c)
  have h1 := lsAux_entry ρ h.1 a b
  have h2 : Complex.normSq (ρ a b) ≤ 1 := by
    have := mul_le_mul (hle a) (hle b) (hd b) zero_le_one
    linarith
  rw [Complex.normSq_eq_norm_sq] at h2
  nlinarith [norm_nonneg (ρ a b)]

lemma lsAux_isClosed (N : ℕ) : IsClosed {ρ : Op N | WildeQIT.IsDensityOperator ρ} := by
  have hset : {ρ : Op N | WildeQIT.IsDensityOperator ρ} =
      {ρ : Op N | ρᴴ = ρ} ∩ (⋂ x : Bits N → ℂ, {ρ : Op N | 0 ≤ star x ⬝ᵥ (ρ *ᵥ x)}) ∩
        {ρ : Op N | ρ.trace = 1} := by
    ext ρ
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, WildeQIT.IsDensityOperator,
      Matrix.posSemidef_iff_dotProduct_mulVec]
    rfl
  rw [hset]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · exact isClosed_eq (continuous_id.matrix_conjTranspose) continuous_id
  · refine isClosed_iInter fun x => ?_
    refine isClosed_le continuous_const ?_
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  · exact isClosed_eq (continuous_id.matrix_trace) continuous_const

lemma lsAux_isCompact (N : ℕ) : IsCompact {ρ : Op N | WildeQIT.IsDensityOperator ρ} := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Bits N =>
      Set.pi Set.univ fun _ : Bits N => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset hK (lsAux_isClosed N) ?_
  · intro ρ hρ
    show ∀ a ∈ Set.univ, ∀ b ∈ Set.univ, ρ a b ∈ Metric.closedBall (0 : ℂ) 1
    intro a _ b _
    rw [Metric.mem_closedBall, dist_zero_right]
    exact lsAux_entry_le_one ρ hρ a b

lemma lsAux_nonempty (N : ℕ) : {ρ : Op N | WildeQIT.IsDensityOperator ρ}.Nonempty := by
  classical
  let i0 : Bits N := fun _ => 0
  refine ⟨Matrix.diagonal (fun j => if j = i0 then (1 : ℂ) else 0), ?_, ?_⟩
  · apply Matrix.PosSemidef.diagonal
    intro j
    by_cases h : j = i0 <;> simp [h]
  · simp [Matrix.trace_diagonal]

theorem solution {N : ℕ} (f : Op N → ℝ) (hf : Continuous f) :
    ∃ σ : Op N, WildeQIT.IsDensityOperator σ ∧
      ∀ τ : Op N, WildeQIT.IsDensityOperator τ → f τ ≤ f σ := by
  obtain ⟨σ, hσ, hmax⟩ := (lsAux_isCompact N).exists_isMaxOn (lsAux_nonempty N) hf.continuousOn
  exact ⟨σ, hσ, fun τ hτ => hmax hτ⟩
