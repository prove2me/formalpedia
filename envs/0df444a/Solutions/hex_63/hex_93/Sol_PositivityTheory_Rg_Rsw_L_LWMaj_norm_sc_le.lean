-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LWMaj.norm_sc_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:44:04.050822+00:00
-- url     : https://prove2.me/submissions/fe389015-839c-4134-94cf-67f1ef817f50

import Mathlib
import Definitions.hex_0c.hex_e9.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LWMajA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LWMaj
open Metric
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
omit [FiniteDimensional ℝ Z]
namespace PositivityTheory.Rg.Rsw.L.LWMaj
theorem _root_.solution (j : ℕ) : ‖(sc j : Z →L[ℝ] Z)‖ ≤ 1 := by
  refine (norm_smul_le _ _).trans ?_
  have h1 : ‖((2 : ℝ) ^ j)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_pow, Real.norm_two]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
  calc ‖((2 : ℝ) ^ j)⁻¹‖ * ‖ContinuousLinearMap.id ℝ Z‖ ≤ 1 * 1 :=
        mul_le_mul h1 ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1
end PositivityTheory.Rg.Rsw.L.LWMaj
