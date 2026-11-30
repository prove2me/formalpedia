-- Prove2me | solution 1 for GlobalTheory.SUCong.levSurj_skewLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:58:23.527687+00:00
-- url     : https://prove2.me/submissions/8a698419-29b8-4d55-9f76-e77707bb88d8

import Mathlib
import Definitions.hex_f8.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodRing
import Definitions.hex_5d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruenceLiftLieElementStatement
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFormHasUnitVectorStatement
import Definitions.hex_b0.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruencePrescribedDetStatement
import Definitions.hex_f5.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelMapSurjectiveSkew
import Theorems.hex_d3.hex_75.Thm_GlobalTheory_SUCong_levSurj_cT_sub
import Theorems.hex_e5.hex_07.Thm_GlobalTheory_SUCong_levSurj_cT_smul
import Theorems.hex_16.hex_00.Thm_GlobalTheory_SUCong_levSurj_cT_cT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.SUCong
open GlobalTheory GlobalTheory.SUCong
namespace GlobalTheory.SUCong
theorem _root_.solution : ∀ {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] (τ : R →+* R)
    (H H' X₀ N : Matrix n n R) (p w t : R), (∀ a, τ (τ a) = a) → w + τ w = 1 → Formalism.UG.cT τ H = H →
    H * H' = 1 → Formalism.UG.cT τ X₀ * H + H * X₀ = p • N → X₀.trace = p * t →
    ∃ X D : Matrix n n R, X = X₀ + p • D ∧ Formalism.UG.cT τ X * H + H * X = 0 := by
  intro R _ n _ _ τ H H' X₀ N p w t hτ hw hH hHH hX₀ _
  have hH'H : H' * H = 1 := mul_eq_one_comm.mp hHH
  have hcH' : Formalism.UG.cT τ H' * H = 1 := by
    have := congrArg (Formalism.UG.cT τ) hHH
    rwa [Formalism.UG.cT_mul, Formalism.UG.cT_one, hH] at this
  have hcY : Formalism.UG.cT τ (H * X₀) = p • N - H * X₀ := by
    rw [Formalism.UG.cT_mul, hH, ← hX₀]; abel
  refine ⟨H' * (w • (H * X₀) - τ w • Formalism.UG.cT τ (H * X₀)), -(H' * (τ w • N)), ?_, ?_⟩
  · rw [hcY, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
      ← Matrix.mul_assoc, hH'H, Matrix.one_mul, Matrix.mul_smul]
    have hw' : w = 1 - τ w := eq_sub_of_add_eq hw
    generalize τ w = c at hw' ⊢
    subst hw'
    module
  · rw [Formalism.UG.cT_mul, Matrix.mul_assoc, hcH', Matrix.mul_one, ← Matrix.mul_assoc, hHH, Matrix.one_mul,
      levSurj_cT_sub, levSurj_cT_smul, levSurj_cT_smul, levSurj_cT_cT τ hτ, hτ]
    abel
end GlobalTheory.SUCong
