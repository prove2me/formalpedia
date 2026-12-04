-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.qs_pow_mul_sqrtQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:48:40.117481+00:00
-- url     : https://prove2.me/submissions/ca639c9f-76db-4270-b37d-200357c1b940

import Mathlib
import Definitions.hex_87.hex_42.Def_GroundTheory_AutomorphicForms_GL2_GJUnramifiedCosets
import Definitions.hex_c6.hex_61.Def_GroundTheory_AutomorphicForms_GL2_GJUnramified
import Theorems.hex_65.hex_c1.Thm_GroundTheory_Automorphic_GodementJacquet_qs_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa MeasureTheory Polynomial Spherical HeckeAlgebra
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (s : ℂ) (m : ℤ) (k : ℕ) :
    qs F (s + (m : ℂ) / 2) ^ k * sqrtQ F ^ (m * k) = qs F s ^ k := by
  have hq : (0 : ℝ) < (LocalField.residueCard F : ℝ) := by
    exact_mod_cast Nat.card_pos
  have key : qs F ((m : ℂ) / 2) * sqrtQ F ^ m = 1 := by
    have h1 : qs F ((m : ℂ) / 2) =
        (((LocalField.residueCard F : ℝ) ^ (-(m : ℝ) / 2) : ℝ) : ℂ) := by
      rw [qs, Complex.ofReal_cpow hq.le]
      push_cast
      ring_nf
    have h2 : sqrtQ F ^ m = (((LocalField.residueCard F : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) := by
      rw [sqrtQ, ← Complex.ofReal_zpow]
      congr 1
      rw [Real.coe_sqrt, NNReal.coe_natCast, Real.sqrt_eq_rpow, ← Real.rpow_intCast,
        ← Real.rpow_mul (Nat.cast_nonneg _), show (1 / 2 : ℝ) * m = m / 2 by ring]
      rfl
    rw [h1, h2, ← Complex.ofReal_mul, ← Real.rpow_add hq, neg_div, neg_add_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  rw [qs_add, mul_pow, _root_.zpow_mul, zpow_natCast, mul_assoc, ← mul_pow, key, one_pow, mul_one]
end GroundTheory.Automorphic.GodementJacquet
