-- Prove2me | solution 1 for Formalism.L2.GenusGluing.Gen.exists_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:30.027561+00:00
-- url     : https://prove2.me/submissions/d7fe6381-bb8c-4481-80fc-fe47d0743002

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
import Theorems.hex_e2.hex_1b.Thm_Formalism_L2_GenusGluing_Gen_exists_star_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.GenusGluing.Gen
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) : ∃ t : E, star t * t = 1 ∧ star t - t ≠ 0 := by
  obtain ⟨θ, hθ⟩ := exists_star_ne hc
  set d : E := θ - star θ with hd_def
  have hd : star d = -d := by rw [hd_def, star_sub, star_star, neg_sub]
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hθ)
  have h2 : (2 : E) ≠ 0 := two_ne_zero
  have hs : (1 + d) ≠ 0 := by
    intro h
    have h' : star (1 + d) = 0 := by rw [h, star_zero]
    rw [star_add, star_one, hd] at h'
    exact h2 (by linear_combination h + h')
  have hsb : (1 - d) ≠ 0 := by
    intro h
    have h' : star (1 - d) = 0 := by rw [h, star_zero]
    rw [star_sub, star_one, hd] at h'
    exact h2 (by linear_combination h + h')
  have e1 : star ((1 + d) * (1 - d)⁻¹) = (1 + d)⁻¹ * (1 - d) := by
    rw [star_mul, star_inv₀, star_sub, star_add, star_one, hd, sub_neg_eq_add, ← sub_eq_add_neg]
  have hsi : (1 + d) * (1 + d)⁻¹ = 1 := mul_inv_cancel₀ hs
  have hsbi : (1 - d) * (1 - d)⁻¹ = 1 := mul_inv_cancel₀ hsb
  refine ⟨(1 + d) * (1 - d)⁻¹, ?_, ?_⟩
  · rw [e1]
    have hinv : (1 + d)⁻¹ * (1 + d) = 1 := inv_mul_cancel₀ hs
    linear_combination (1 - d) * (1 - d)⁻¹ * hinv + hsbi
  · rw [e1]
    intro h
    have h4 : (4 : E) * d = 0 := by
      linear_combination (-((1 + d) * (1 - d))) * h + (1 - d) ^ 2 * hsi - (1 + d) ^ 2 * hsbi
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact absurd h5 (by norm_num)
    · exact hd0 h5
end Formalism.L2.GenusGluing.Gen
