-- Prove2me | solution 1 for GlobalTheory.T.finite_adele_norm_product_integer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:47:20.484378+00:00
-- url     : https://prove2.me/submissions/f1141b4e-aa69-4363-aa31-610e310986e1

import Mathlib
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductIntegerStatement
import Theorems.hex_00.hex_82.Thm_GlobalTheory_exists_nat_finprod_nnnorm_eq_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (c : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v), (∀ v, c v ≠ 0) → (∀ v, ‖c v‖₊ ≤ 1) →
    (Function.mulSupport fun v => ‖c v‖₊).Finite →
    ∃ m : ℕ, 0 < m ∧ (∏ᶠ v, ‖c v‖₊) = (m : ℝ≥0)⁻¹ ∧ ∀ v, ‖(m : Fv F v)‖₊ ≤ ‖c v‖₊ := by
  first | exact @GlobalTheory.exists_nat_finprod_nnnorm_eq_inv | exact GlobalTheory.exists_nat_finprod_nnnorm_eq_inv | (intros; apply GlobalTheory.exists_nat_finprod_nnnorm_eq_inv <;> assumption)
end _root_.GlobalTheory.T
