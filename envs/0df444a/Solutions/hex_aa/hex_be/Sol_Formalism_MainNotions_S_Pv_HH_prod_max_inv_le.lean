-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.HH.prod_max_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:49.896988+00:00
-- url     : https://prove2.me/submissions/df8e2c8c-d550-448c-82ce-a271f3d056dc

import Definitions.hex_bf.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DifferentIdealMapNeBot
import Definitions.hex_63.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_HHInt
import Theorems.hex_da.hex_a6.Thm_Formalism_MainNotions_S_Pv_HH_max_inv_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.HH
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
namespace Formalism.MainNotions.S.Pv.HH
theorem _root_.solution {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 < x i) (h1 : 1 ≤ ∏ i, x i) :
    ∏ i, max 1 (x i)⁻¹ ≤ ∏ i, max 1 (x i) := by
  have hP : 0 < ∏ i, x i := Finset.prod_pos fun i _ => hx i
  have hM : 0 ≤ ∏ i, max 1 (x i) := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  calc ∏ i, max 1 (x i)⁻¹ = ∏ i, (max 1 (x i) / x i) := Finset.prod_congr rfl fun i _ => max_inv_eq (hx i)
    _ = (∏ i, max 1 (x i)) / ∏ i, x i := Finset.prod_div_distrib _ _
    _ ≤ ∏ i, max 1 (x i) := div_le_self hM h1
end Formalism.MainNotions.S.Pv.HH
