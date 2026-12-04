-- Prove2me | solution 1 for Formalism.L2.Col.cauchy_schwarz_finite_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T18:22:41.095624+00:00
-- url     : https://prove2.me/submissions/12ca42e6-7116-43bd-a635-6cbbe68275bb

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {σ : Type}
namespace Formalism.L2.Col
theorem _root_.solution {β : Type} [Fintype β] (c z : β → ℂ) : ‖∑ b, c b * z b‖ ^ 2 ≤ (∑ b, ‖c b‖ ^ 2) * ∑ b, ‖z b‖ ^ 2 := by
  have h1 : ‖∑ b, c b * z b‖ ≤ ∑ b, ‖c b‖ * ‖z b‖ :=
    (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _))
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => ‖c b‖) (fun b => ‖z b‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
end Formalism.L2.Col
