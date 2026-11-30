-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Capelli.cminor_succ_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T12:24:47.680278+00:00
-- url     : https://prove2.me/submissions/712a5b78-fd20-4823-b42e-42ebcf19a677

import Definitions.hex_f7.hex_a9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_CapelliCentralStatement
import Definitions.hex_df.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_CapelliIdentity_BasicCycleRangeLastCastSucc
import Theorems.hex_a5.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_permIns_zero
import Theorems.hex_99.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_permIns_succ
import Theorems.hex_b2.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_sign_permIns
import Theorems.hex_41.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_sum_perm_succ
import Theorems.hex_b5.hex_fc.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Capelli_basic_zsmul_sign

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
open ReciprocityTheory.ChartRestriction.DS
variable {𝒰 : Type*} [Ring 𝒰] [Algebra ℂ 𝒰] {n : ℕ} (E : Fin n → Fin n → 𝒰)
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
theorem _root_.solution {p : ℕ} (R C : Fin (p + 1) → Fin n) (x : ℂ) :
    cminor E R C x = ∑ i : Fin (p + 1), ((-1 : ℂ) ^ (i : ℕ)) •
      (capEntry E x (R i) (C 0) * cminor E (R ∘ i.succAbove) (C ∘ Fin.succ) (x - 1)) := by
  have e : ∀ t : ℂ, x - (t + 1) = x - 1 - t := fun t => by ring
  unfold cminor
  refine (sum_perm_succ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [sign_permIns, List.ofFn_succ, List.prod_cons, permIns_zero, permIns_succ, Fin.val_zero,
    Fin.val_succ, Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, e, Function.comp_apply,
    basic_zsmul_sign]
end ReciprocityTheory.ChartRestriction.DS.Lap.Capelli
