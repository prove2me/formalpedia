-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.strictAnti_of_consecutive_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:50:46.94021+00:00
-- url     : https://prove2.me/submissions/962bd8f7-a81e-4059-8897-ab11c0d415b7

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
import Definitions.hex_ae.hex_d1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CoordinateEqPartialSumDifference

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {f : Fin n → ℝ} (h : ∀ a b : Fin n, b.val = a.val + 1 → f b < f a) :
    StrictAnti f := by
  intro a b hab
  have key : ∀ d : ℕ, ∀ b : Fin n, b.val = a.val + d + 1 → f b < f a := by
    intro d
    induction d with
    | zero => intro b hb; exact h a b (by omega)
    | succ d ih =>
      intro b hb
      have hc : a.val + d + 1 < n := by have := b.isLt; omega
      exact lt_trans (h ⟨a.val + d + 1, hc⟩ b (by show b.val = a.val + d + 1 + 1; omega))
        (ih ⟨a.val + d + 1, hc⟩ rfl)
  exact key (b.val - a.val - 1) b (by have := Fin.lt_def.1 hab; omega)
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
