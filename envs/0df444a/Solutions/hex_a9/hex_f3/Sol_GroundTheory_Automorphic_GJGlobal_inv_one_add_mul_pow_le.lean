-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.inv_one_add_mul_pow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:16:16.573531+00:00
-- url     : https://prove2.me/submissions/b3cf372c-0069-47cf-abca-521f678b39c8

import Mathlib
import Definitions.hex_f7.hex_a7.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalDefs
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_d1.hex_25.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDecay
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Topology Filter Set
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
open GroundTheory.Global GJMatrix
variable {K : Type*} [Field K] [NumberField K]
variable {n : ℕ}
variable {n : ℕ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution {ρ w : ℝ} (hρ : 0 < ρ) (hw : 0 ≤ w) (M : ℕ) :
    ((1 + ρ * w) ^ M)⁻¹ ≤ (max 1 ρ⁻¹) ^ M * ((1 + w) ^ M)⁻¹ := by
  have hm1 : 1 ≤ max 1 ρ⁻¹ := le_max_left _ _
  have hm0 : 0 < max 1 ρ⁻¹ := zero_lt_one.trans_le hm1
  have hmρ : 1 ≤ max 1 ρ⁻¹ * ρ := by
    rcases le_total 1 ρ⁻¹ with h | h
    · rw [max_eq_right h, inv_mul_cancel₀ hρ.ne']
    · rw [max_eq_left h, one_mul]
      exact (inv_le_one₀ hρ).1 h
  have h1 : 1 + w ≤ max 1 ρ⁻¹ * (1 + ρ * w) := by nlinarith
  have hp : 0 < 1 + ρ * w := by positivity
  calc ((1 + ρ * w) ^ M)⁻¹ = (max 1 ρ⁻¹) ^ M * ((max 1 ρ⁻¹ * (1 + ρ * w)) ^ M)⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm0.ne'), one_mul]
    _ ≤ (max 1 ρ⁻¹) ^ M * ((1 + w) ^ M)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity)
          h1 M)) (by positivity)
end GroundTheory.Automorphic.GJGlobal
