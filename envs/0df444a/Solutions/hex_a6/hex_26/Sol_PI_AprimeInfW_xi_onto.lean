-- Prove2me | solution 1 for PI.AprimeInfW.xi_onto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:32:03.180533+00:00
-- url     : https://prove2.me/submissions/f78eda9a-d4c9-4667-894f-e840882d5fde

import Mathlib
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
import Theorems.hex_70.hex_80.Thm_PI_AprimeInfW_sgn_mul_self
import Theorems.hex_2e.hex_0e.Thm_PI_AprimeInfW_star_sgn
import Theorems.hex_16.hex_1b.Thm_P2M_PI_AprimeInfW_star_I__6718319e5150
import Theorems.hex_fe.hex_21.Thm_PI_AprimeInfW_lie_apply
import Theorems.hex_b6.hex_a2.Thm_PI_AprimeInfW_cpx_reim
import Theorems.hex_59.hex_9a.Thm_PI_AprimeInfW_inv_sqrt_two_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
variable {n k m : ℕ} (ε : Fin n → Bool) (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S})
  (eU : Fin m ≃ {i // i ∉ S}) {η : Type} [Fintype η] (H : EuclideanSpace ℝ η →ₗ[ℝ] Matrix (Fin m) (Fin m) ℂ)
namespace PI.AprimeInfW
theorem _root_.solution (hs : ∀ M : Matrix (Fin m) (Fin m) ℂ, Mᴴ = M → ∃ t, H t = M) (ξ : Matrix (Fin n) (Fin n) ℂ)
    (h1 : ξᴴ * Formalism.REAL.Jm ε + Formalism.REAL.Jm ε * ξ = 0) (h2 : ∀ i ∈ S, ∀ j ∈ S, ξ i j = 0) :
    ∃ z, xiF ε S eS eU H z = ξ := by
  have hξ : ∀ i j, star (ξ j i) * sgn ε j + sgn ε i * ξ i j = 0 := fun i j => by
    have h := congrFun (congrFun h1 i) j
    rwa [lie_apply, Matrix.zero_apply] at h
  let u : EuclideanSpace ℝ (Fin k × Fin m × Bool) :=
    reim (Matrix.of fun a b => (Real.sqrt 2 : ℂ) * ξ (eS a) (eU b))
  let M : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun a b => -Complex.I * sgn ε (eU a) * ξ (eU a) (eU b)
  have hM : Mᴴ = M := by
    ext a b
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul', star_neg, star_I', star_sgn]
    linear_combination Complex.I * hξ (eU a) (eU b)
  obtain ⟨t, ht⟩ := hs M hM
  have e2 : ∀ w : ℂ, r2 * ((Real.sqrt 2 : ℂ) * w) = w := fun w => by rw [← mul_assoc, inv_sqrt_two_mul, one_mul]
  refine ⟨(u, t), ?_⟩
  ext i j
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [xiF, hi, hj, h2 i hi j hj]
  · simp only [xiF, dif_pos hi, dif_neg hj, u, cpx_reim, Matrix.of_apply, Equiv.apply_symm_apply, e2]
  · simp only [xiF, dif_neg hi, dif_pos hj, u, cpx_reim, Matrix.of_apply, Equiv.apply_symm_apply, e2]
    linear_combination (-(sgn ε i)) * hξ i j + ξ i j * sgn_mul_self ε i
  · simp only [xiF, dif_neg hi, dif_neg hj, ht, M, Matrix.of_apply, Equiv.apply_symm_apply]
    linear_combination (-(sgn ε i) ^ 2 * ξ i j) * Complex.I_sq + ξ i j * sgn_mul_self ε i
end PI.AprimeInfW
