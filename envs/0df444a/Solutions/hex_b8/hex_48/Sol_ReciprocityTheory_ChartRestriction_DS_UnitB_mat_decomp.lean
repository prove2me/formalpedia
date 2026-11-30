-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitB.mat_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:33:26.380236+00:00
-- url     : https://prove2.me/submissions/ef2056a1-ee33-4281-9de8-690125855d95

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (T : Fin n → Fin n → Module.End ℂ W)
namespace ReciprocityTheory.ChartRestriction.DS.UnitB
theorem _root_.solution (Y Z : Matrix (Fin n) (Fin n) ℂ) :
    Y = (1 / 2 : ℂ) • (Y - Z) + (-(Complex.I / 2)) • (Complex.I • (Y + Z)) := by
  rw [smul_smul, show -(Complex.I / 2) * Complex.I = 1 / 2 by
    rw [neg_mul, div_mul_eq_mul_div, Complex.I_mul_I]; ring, ← smul_add, sub_add_add_cancel,
    ← two_smul ℂ Y, smul_smul]
  norm_num
end ReciprocityTheory.ChartRestriction.DS.UnitB
