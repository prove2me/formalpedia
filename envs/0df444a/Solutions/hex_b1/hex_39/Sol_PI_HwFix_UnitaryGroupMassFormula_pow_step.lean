-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.pow_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:41:33.356106+00:00
-- url     : https://prove2.me/submissions/2ab93ecc-9977-4f16-bde2-7f02ab1a47ce

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_ba.hex_e6.Thm_PI_HwFix_UnitaryGroupMassFormula_monomial_mem_Ge
import Theorems.hex_0b.hex_01.Thm_PI_HwFix_UnitaryGroupMassFormula_X_mem_Ge
import Theorems.hex_80.hex_10.Thm_PI_HwFix_UnitaryGroupMassFormula_mul_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution (w : σ → ℕ) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K)
    (hφ : ∀ v, φ (X v) - X v ∈ Ge w (w v + 1)) (v : σ) (k : ℕ) :
    φ (X v ^ k) - X v ^ k ∈ Ge w (k * w v + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have hk : (X v : MvPolynomial σ K) ^ k ∈ Ge w (k * w v) := by
      have h := monomial_mem_Ge (K := K) w (Finsupp.single v k) 1
      rwa [Finsupp.weight_single, smul_eq_mul, ← X_pow_eq_monomial] at h
    have h := mul_step w φ hk (X_mem_Ge w v) ih (hφ v)
    have e : (k + 1) * w v + 1 = k * w v + w v + 1 := by ring
    rwa [e]
end PI.HwFix.UnitaryGroupMassFormula
