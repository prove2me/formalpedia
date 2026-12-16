-- Prove2me | solution 1 for GlobalTheory.T.rationalApproximations_differ_by_congruent_to_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:56:13.99172+00:00
-- url     : https://prove2.me/submissions/991d023d-fe6b-4278-850a-7d99de3b41dc

import Mathlib
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOne
import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOneStatement
import Theorems.hex_aa.hex_cf.Thm_Formalism_L2_Th1_A_Q1_first
import Theorems.hex_7e.hex_93.Thm_GlobalTheory_TwU_CongTwo_intAt_inv_mul_of_nearAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TwU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (g₁ g₂ : GL (Fin N) E), 0 < n → NearAt P n x g₁ → NearAt P n x g₂ → ∀ a b : Fin N, IntAt P ((((qOf P : ℕ) : E) ^ n)⁻¹ * (((g₁⁻¹ * g₂ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) - 1) a b) := by
  first | exact @GlobalTheory.TwU.CongTwo.intAt_inv_mul_of_nearAt | exact GlobalTheory.TwU.CongTwo.intAt_inv_mul_of_nearAt | (intros; apply GlobalTheory.TwU.CongTwo.intAt_inv_mul_of_nearAt <;> assumption)
end _root_.GlobalTheory.T
