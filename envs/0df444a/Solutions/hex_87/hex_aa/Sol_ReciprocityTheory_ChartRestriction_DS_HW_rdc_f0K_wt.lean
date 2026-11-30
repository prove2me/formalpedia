-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.rdc_f0K_wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:45:16.844772+00:00
-- url     : https://prove2.me/submissions/8bbf2134-c2b2-46b6-a21b-c293ffde9eb3

import Definitions.hex_47.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelDer
import Definitions.hex_28.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_InhabA
import Definitions.hex_91.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelFun
import Theorems.hex_97.hex_1c.Thm_ReciprocityTheory_ChartRestriction_DS_HW_mexp_nonneg
import Theorems.hex_7c.hex_7d.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_rdc
import Theorems.hex_3f.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_line
import Theorems.hex_23.hex_5e.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_blk_dg
import Theorems.hex_f8.hex_a4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_tele
import Theorems.hex_7d.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_HW_hwmf_bd_single
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix
namespace ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem f0_dg_lemma (ε : Fin n → Bool) (m : Fin n → ℤ) (a : Fin n) (X : Matrix (Fin n) (Fin n) ℂ)
    (s : ℂ) : f0 ε m (X * (1 + s • single a a (1 : ℂ))) =
      f0 ε m X * (1 + s) ^ (∑ c ∈ Finset.univ.filter (fun c : Fin n => ε a = ε c ∧ a ≤ c),
        (mexp ε m c).toNat) := by
  unfold f0
  simp only [hwmf_blk_dg, mul_pow, Finset.prod_mul_distrib, ite_pow, one_pow]
  congr 1
  rw [← Finset.prod_filter, Finset.prod_pow_eq_pow_sum]
end ReciprocityTheory.ChartRestriction.DS.HW
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution (ε : Fin n → Bool) {m : Fin n → ℤ} (hm : NonnegDom ε m) (a : Fin n) (x : KG ε) :
    rdc ε (Matrix.single a a 1) (f0K ε m) x = ((m a : ℤ) : ℂ) * f0K ε m x := by
  rw [hwmf_rdc, hwmf_bd_single ε rfl]
  have h1 := hwmf_line ε m (toMK x) (single a a 1)
  have hc : (fun s : ℂ => f0 ε m (toMK x * (1 + s • single a a (1 : ℂ)))) = fun s =>
      f0 ε m (toMK x) * (1 + s) ^ (∑ c ∈ Finset.univ.filter (fun c : Fin n => ε a = ε c ∧ a ≤ c),
        (mexp ε m c).toNat) := by
    funext s
    exact f0_dg_lemma ε m a (toMK x) s
  rw [hc] at h1
  have h2 := (((hasDerivAt_id' (0 : ℂ)).const_add 1).pow (∑ c ∈ Finset.univ.filter
    (fun c : Fin n => ε a = ε c ∧ a ≤ c), (mexp ε m c).toNat)).const_mul (f0 ε m (toMK x))
  rw [h1.unique h2]
  have hsum : ((∑ c ∈ Finset.univ.filter (fun c : Fin n => ε a = ε c ∧ a ≤ c), (mexp ε m c).toNat : ℕ) : ℤ)
      = m a := by
    rw [Nat.cast_sum, ← hwmf_tele ε m _ a rfl]
    exact Finset.sum_congr rfl fun c _ => Int.toNat_of_nonneg (mexp_nonneg ε hm c)
  have hsumC : ((∑ c ∈ Finset.univ.filter (fun c : Fin n => ε a = ε c ∧ a ≤ c), (mexp ε m c).toNat : ℕ) : ℂ)
      = ((m a : ℤ) : ℂ) := by
    rw [← hsum, Int.cast_natCast]
  simp only [add_zero, one_pow, mul_one]
  rw [hsumC]
  unfold f0K
  ring
end ReciprocityTheory.ChartRestriction.DS.HW
