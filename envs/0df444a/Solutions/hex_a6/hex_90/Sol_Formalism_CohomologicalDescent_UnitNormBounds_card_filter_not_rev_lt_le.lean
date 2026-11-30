-- Prove2me | solution 1 for Formalism.CohomologicalDescent.UnitNormBounds.card_filter_not_rev_lt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T23:03:38.994196+00:00
-- url     : https://prove2.me/submissions/37811587-6067-4aa6-861b-fec246dc1127

import Definitions.hex_ba.hex_f5.Def_Formalism_PieriBlockIdeals_FactorialValuationSum
import Definitions.hex_71.hex_82.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LabelSumNeedsLeFalse
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_0c.hex_52.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LastGradedImpliesOneBlock
import Definitions.hex_12.hex_59.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_UnitNormBounds
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.UnitNormBounds
open Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LD
namespace Formalism.CohomologicalDescent.UnitNormBounds
theorem _root_.solution (k j : ℕ) (p : Fin (k + j) → Prop) [DecidablePred p] :
    (Finset.univ.filter fun b : Fin (k + j) => ¬ (Fin.rev b).val < k ∧ p b).card ≤ j := by
  have h := Finset.card_le_card_of_injOn (s := Finset.univ.filter fun b : Fin (k + j) => ¬ (Fin.rev b).val < k ∧ p b)
    (t := Finset.range j) (fun b => b.val)
    (by
      intro b hb
      have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.1
      have h2 := Fin.val_rev b
      have h3 := b.isLt
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by show b.val < j; omega)))
    (by
      intro a _ b _ hab
      exact Fin.ext hab)
  simpa using h
end Formalism.CohomologicalDescent.UnitNormBounds
