-- Prove2me | solution 1 for GlobalTheory.T.uniformizer_order_multiplicative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:26:03.798349+00:00
-- url     : https://prove2.me/submissions/65898e01-61c6-4c6c-b3f7-541584342482

import Mathlib
import Definitions.hex_55.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicative
import Mathlib
import Definitions.hex_52.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdEqZeroOfUnderEqBot
import Definitions.hex_57.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformizerOrderMultiplicativeStatement
import Theorems.hex_df.hex_1c.Thm_GlobalTheory_SteinFibre_ord_eq_mul_ord_uniformizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] [IsDedekindDomain Γ(X, ⊤)] (z : X)
    (P : Ideal Γ(X, ⊤)) (π a : Γ(X, ⊤)) (n : ℕ), P.IsPrime → P ≠ ⊥ → GlobalTheory.SteinFibre.under z = P → π ∈ P →
    π ∉ P ^ 2 → a ∈ P ^ n → a ∉ P ^ (n + 1) →
      Scheme.ord (algebraMap Γ(X, ⊤) X.functionField a) z =
        n * Scheme.ord (algebraMap Γ(X, ⊤) X.functionField π) z := by
  first | exact @GlobalTheory.SteinFibre.ord_eq_mul_ord_uniformizer | exact GlobalTheory.SteinFibre.ord_eq_mul_ord_uniformizer | (intros; apply GlobalTheory.SteinFibre.ord_eq_mul_ord_uniformizer <;> assumption)
end _root_.GlobalTheory.T
