-- Prove2me | solution 1 for QuantumStateIdentity321.Schur.Supplement.theorem_5_1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:18:40.323483+00:00
-- url     : https://prove2.me/submissions/b979c32d-be5a-45d7-a665-be4d2e8d8e3f

import Definitions.hex_d3.hex_2a.Def_QuantumStateIdentity321_Schur_Supplement_LowerBound

open QuantumStateIdentity321.Schur QuantumStateIdentity321.Schur.Supplement

private lemma norm_qubit (a b : ℂ) :
    ‖qubit a b‖ = Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rfl

private lemma qubit_inner_bounds (a b c d : ℂ) :
    ‖c‖ * ‖a‖ - ‖d‖ * ‖b‖ ≤ ‖inner ℂ (qubit a b) (qubit c d)‖ ∧
    ‖inner ℂ (qubit a b) (qubit c d)‖ ≤ ‖c‖ * ‖a‖ + ‖d‖ * ‖b‖ := by
  have he : inner ℂ (qubit a b) (qubit c d) = c * star a + d * star b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    rfl
  rw [he]
  constructor
  · simpa only [norm_neg, sub_neg_eq_add, norm_mul, norm_star] using
      norm_sub_norm_le (c * star a) (-(d * star b))
  · simpa only [norm_mul, norm_star] using norm_add_le (c * star a) (d * star b)

theorem solution (n : ℕ) (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1 / 2) (α : ℝ)
    (hα0 : 0 ≤ α) (hα1 : α ≤ Real.pi / 2) (hα : α ≤ problem1Angle ε)
    (θ : Fin n → ℝ) (hθ : IsPhaseVector θ) :
    ((∀ j, ‖yesInput α θ j‖ = 1) ∧ IsYesInstance ε (yesInput α θ)) ∧
      ∀ i : Fin n, (∀ j, ‖noInput α θ i j‖ = 1) ∧ IsNoInstance ε (noInput α θ i) := by
  clear hθ -- The bounds hold for arbitrary real phases.
  have hc := Complex.norm_of_nonneg (Real.cos_nonneg_of_mem_Icc
    (show α ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨by linarith [Real.pi_pos], hα1⟩))
  have hs := Complex.norm_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0
    (by linarith [Real.pi_pos]))
  have hψ (j : Fin n) : ‖yesInput α θ j‖ = 1 := by
    simp only [yesInput, psiPhase, norm_qubit, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, hc, hs, Real.cos_sq_add_sin_sq, Real.sqrt_one]
  have hφ (j : Fin n) : ‖phiPhase α (θ j)‖ = 1 := by
    simp only [phiPhase, norm_qubit, norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, hc, hs, Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have hcos : Real.sqrt (1 - ε) ≤ Real.cos (2 * α) := by
    unfold problem1Angle at hα
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0 ≤ 2 * α)
      (Real.arccos_le_pi (Real.sqrt (1 - ε))) (by linarith)
    rw [Real.cos_arccos (by linarith [Real.sqrt_nonneg (1 - ε)])
      (Real.sqrt_le_one.mpr (by linarith))] at h
    exact h
  have hsin : Real.sin (2 * α) ^ 2 ≤ ε := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hcos 2
    rw [Real.sq_sqrt (by linarith : 0 ≤ 1 - ε)] at h
    linarith [Real.sin_sq_add_cos_sq (2 * α)]
  refine ⟨⟨hψ, ?_⟩, ?_⟩
  · intro i j _
    rw [fidelity, Complex.normSq_eq_norm_sq, ← Real.sqrt_le_left (norm_nonneg _)]
    refine hcos.trans (le_trans ?_ (qubit_inner_bounds _ _ _ _).1)
    simp only [Real.cos_two_mul', norm_mul, Complex.norm_exp_ofReal_mul_I,
      one_mul, hc, hs, sq, le_refl]
  · intro i
    constructor
    · intro j
      by_cases h : j = i
      · subst j
        rw [noInput, Function.update_self]
        exact hφ i
      · rw [noInput, Function.update_of_ne h]
        exact hψ j
    · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
      obtain ⟨j, hj⟩ := exists_ne i
      refine ⟨i, j, hj.symm, ?_⟩
      rw [noInput, Function.update_self, Function.update_of_ne hj,
        fidelity, Complex.normSq_eq_norm_sq]
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hsin
      refine le_trans (qubit_inner_bounds _ _ _ _).2 ?_
      simp only [Real.sin_two_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hc, hs]
      exact le_of_eq (by ring)
