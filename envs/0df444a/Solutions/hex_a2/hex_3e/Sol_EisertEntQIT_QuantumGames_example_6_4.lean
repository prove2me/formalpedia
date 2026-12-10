-- Prove2me | solution 1 for EisertEntQIT.QuantumGames.example_6_4
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:15.855182+00:00
-- url     : https://prove2.me/submissions/a369a04a-e4cb-4f79-b6ae-a17d738d5bb7

import Mathlib
import Definitions.hex_ef.hex_de.Def_EisertEntQIT_QuantumGames_TwoQubitGame


open scoped Kronecker Matrix

namespace EisertEntQIT.QuantumGames

theorem e64_conj (ψ : TwoQubitVec) (K : TwoQubitOp) :
    K * projector ψ * Kᴴ = projector (K *ᵥ ψ) := by
  rw [projector, projector, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.star_mulVec]

theorem e64_trace (a b : TwoQubitVec) :
    Matrix.trace (projector a * projector b) = (star a ⬝ᵥ b) * (a ⬝ᵥ star b) := by
  rw [projector, projector, Matrix.vecMulVec_mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_smul,
    smul_eq_mul]

theorem e64_opM : opM = twoParam (Real.pi / 2) (Real.pi / 2) := by
  have h4 : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  have hs : (Real.sqrt 2 / 2 : ℝ) = (Real.sqrt 2)⁻¹ := by
    field_simp; rw [Real.sq_sqrt (by norm_num)]
  have he : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.ofReal_div]; push_cast; exact Complex.exp_pi_div_two_mul_I
  have he' : Complex.exp (-(((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, he, Complex.inv_I]
  rw [twoParam, he, he', h4, Real.cos_pi_div_four, Real.sin_pi_div_four, hs]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [opM] <;> ring

theorem e64_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem e64_prob (V : Op) (hV : V = opC ∨ V = opD) (x y : Fin 2) :
    Matrix.trace (projector (outcomeVec psiCC x y) * projector ((opM ⊗ₖ V) *ᵥ psiCC)) =
      if x = 1 then 1 / 2 else 0 := by
  rw [e64_trace]
  have h := e64_sq
  have hI := Complex.I_sq
  rcases hV with rfl | rfl <;> fin_cases x <;> fin_cases y <;>
  · simp [outcomeVec, classicalOp, opC, opD, opM, psiCC, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, Pi.single_apply,
      Matrix.one_apply]
    field_simp
    grind

theorem e64_payoff (pB : ℝ) : payoffVsClassicalMix psiCC pdTableA opM pB = 3 := by
  have hl : ∀ V : Op, localAction (projector psiCC) opM V = projector ((opM ⊗ₖ V) *ᵥ psiCC) :=
    fun V => e64_conj _ _
  simp only [payoffVsClassicalMix, expectedPayoff, outcomeProb, hl, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, e64_prob opC (Or.inl rfl), e64_prob opD (Or.inr rfl)]
  simp [Fin.sum_univ_two, pdTableA]
  ring

end EisertEntQIT.QuantumGames

open EisertEntQIT.QuantumGames in
theorem solution :
    opM = twoParam (Real.pi / 2) (Real.pi / 2) ∧ opM ∈ S62 ∧
    ∀ pB ∈ Set.Icc (0 : ℝ) 1, payoffVsClassicalMix psiCC pdTableA opM pB = 3 := by
  refine ⟨e64_opM, ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, Real.pi / 2,
    ⟨by positivity, le_refl _⟩, e64_opM⟩, fun pB _ => e64_payoff pB⟩
