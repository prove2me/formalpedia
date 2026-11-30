-- Prove2me | solution 1 for GlobalTheory.T.tendsto_zero_of_open_set_linear_roots
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:00.548854+00:00
-- url     : https://prove2.me/submissions/3d8fc363-0886-4bdc-a382-b7e75ffbc7b7

import Mathlib
import Definitions.hex_f0.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRoots
import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_92.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoZeroOfOpenSetLinearRootsStatement
import Theorems.hex_70.hex_22.Thm_GlobalTheory_tendsto_zero_linRoot_pow_of_isOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {α : Type} (l : Filter α) {ι : Type} [Fintype ι] {N : ℕ} (Λ : α → MvPolynomial (ι × Fin N) ℝ →ₗ[ℝ] ℝ) (d : ℕ) (U : Set (ι → Fin N → ℝ)), IsOpen U → U.Nonempty → (∀ u ∈ U, Tendsto (fun a => Λ a (linRoot u ^ d)) l (𝓝 0)) → ∀ v : ι → Fin N → ℝ, Tendsto (fun a => Λ a (linRoot v ^ d)) l (𝓝 0) := by
  first | exact @GlobalTheory.tendsto_zero_linRoot_pow_of_isOpen | exact GlobalTheory.tendsto_zero_linRoot_pow_of_isOpen | (intros; apply GlobalTheory.tendsto_zero_linRoot_pow_of_isOpen <;> assumption)
end _root_.GlobalTheory.T
