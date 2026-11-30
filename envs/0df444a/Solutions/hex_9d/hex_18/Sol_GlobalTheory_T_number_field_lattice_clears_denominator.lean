-- Prove2me | solution 1 for GlobalTheory.T.number_field_lattice_clears_denominator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:37:41.972675+00:00
-- url     : https://prove2.me/submissions/e4607aef-9ec0-43e5-bf21-8be37d5ea776

import Mathlib
import Definitions.hex_83.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumberFieldLatticeClearsDenominator
import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_26.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumberFieldLatticeClearsDenominatorStatement
import Theorems.hex_1a.hex_f2.Thm_GlobalTheory_exists_ne_zero_smul_mem_of_kspan_eq_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {K : Type} [Field K] [NumberField K] {m : ℕ} (L : Submodule (𝓞 K) (Fin m → K)), Submodule.span K (L : Set (Fin m → K)) = ⊤ → ∀ x : Fin m → K, ∃ d : 𝓞 K, d ≠ 0 ∧ d • x ∈ L := by
  first | exact @GlobalTheory.exists_ne_zero_smul_mem_of_kspan_eq_top | exact GlobalTheory.exists_ne_zero_smul_mem_of_kspan_eq_top | (intros; apply GlobalTheory.exists_ne_zero_smul_mem_of_kspan_eq_top <;> assumption)
end _root_.GlobalTheory.T
