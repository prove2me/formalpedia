-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.LevR.smul_finsum_sub_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:39:58.493131+00:00
-- url     : https://prove2.me/submissions/757fd75a-4600-4414-b6de-4de1727ed8ed

import Mathlib
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_9e.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalizationQuotientSeparatedDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LevR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {R M : Type} [Field R] [AddCommGroup M] [Module R M]
namespace Formalism.MainNotions.UnusedSlot80.LevR
theorem _root_.solution (S : Submodule R M) (c : R) {g : ℕ → M} (hfin : (Function.support g).Finite)
    (w : M) (h0 : c • g 0 - w ∈ S) (hg : ∀ i, 1 ≤ i → c • g i ∈ S) : c • (∑ᶠ i, g i) - w ∈ S := by
  classical
  rw [finsum_eq_sum_of_support_subset g (s := insert 0 hfin.toFinset)
    (fun x hx => Finset.mem_coe.mpr (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hx))),
    ← Finset.add_sum_erase _ g (Finset.mem_insert_self 0 _), smul_add, Finset.smul_sum]
  have hs : ∑ i ∈ (insert 0 hfin.toFinset).erase 0, c • g i ∈ S :=
    Submodule.sum_mem _ fun i hi => hg i (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hi))
  have e : c • g 0 + ∑ i ∈ (insert 0 hfin.toFinset).erase 0, c • g i - w =
      (c • g 0 - w) + ∑ i ∈ (insert 0 hfin.toFinset).erase 0, c • g i := by abel
  rw [e]
  exact S.add_mem h0 hs
end Formalism.MainNotions.UnusedSlot80.LevR
