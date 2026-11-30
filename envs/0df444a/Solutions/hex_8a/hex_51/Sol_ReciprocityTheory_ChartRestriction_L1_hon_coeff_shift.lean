-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.hon_coeff_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:04:33.699896+00:00
-- url     : https://prove2.me/submissions/bbcd9878-aace-4a92-bfd8-6ba1786a1765

import Mathlib
import Definitions.hex_a9.hex_ea.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonF
import Definitions.hex_77.hex_f9.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonG
import Definitions.hex_5c.hex_16.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgHonH
import Theorems.hex_d2.hex_37.Thm_ReciprocityTheory_ChartRestriction_L1_twC_zero
import Theorems.hex_66.hex_c1.Thm_ReciprocityTheory_ChartRestriction_L1_twC_shift
import Theorems.hex_5b.hex_a3.Thm_ReciprocityTheory_ChartRestriction_L1_twC_of_not_dvd
import Theorems.hex_18.hex_e8.Thm_ReciprocityTheory_ChartRestriction_L1_hon_norm_pow_apply
import Theorems.hex_16.hex_1c.Thm_ReciprocityTheory_ChartRestriction_L1_hon_coeff_unif
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K] {l : ℕ}
  {σ : K →+* K}
variable {lam : PowerSeries K} {Φ : MvPowerSeries (Fin 2) K} {A : PowerSeries K} {a : K}
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hl : 2 ≤ l) (τ : K →+* K) (hτ : ∀ x, ‖τ x‖ = ‖x‖) (c : ℕ → K)
    (h0 : constantCoeff lam = 0)
    (E : ∀ n, ‖(l : K) * coeff n lam - ∑ i ∈ (Finset.range n).filter (fun i => (l ^ 2) ^ (i + 1) ∣ n),
      c i * (τ ^ (i + 1)) (coeff (n / (l ^ 2) ^ (i + 1)) lam)‖ ≤ ‖(l : K)‖) {n M : ℕ} (hM : n ≤ M)
    (i : ℕ) :
    ‖(l : K) * twC l τ lam n i - ∑ j ∈ Finset.range M, (τ ^ i) (c j) * twC l τ lam n (i + j + 1)‖
      ≤ ‖(l : K)‖ := by
  by_cases hd : (l ^ 2) ^ i ∣ n
  · have e1 : twC l τ lam n i = (τ ^ i) (coeff (n / (l ^ 2) ^ i) lam) := by
      rw [← twC_zero (l := l) τ (n / (l ^ 2) ^ i), twC_shift τ hd 0, add_zero]
    have e2 : ∀ j, twC l τ lam n (i + j + 1) = (τ ^ i) (twC l τ lam (n / (l ^ 2) ^ i) (j + 1)) := by
      intro j
      rw [twC_shift τ hd (j + 1), add_assoc]
    have hn' : n / (l ^ 2) ^ i ≤ M := le_trans (Nat.div_le_self _ _) hM
    have key := hon_coeff_unif hl τ c h0 E hn'
    rw [← hon_norm_pow_apply τ hτ i] at key
    convert key using 2
    rw [map_sub, map_mul, map_natCast, e1, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, e2]
  · have e1 : twC l τ lam n i = 0 := by simpa using twC_of_not_dvd (lam := lam) τ hd 0
    have e2 : ∀ j, twC l τ lam n (i + j + 1) = 0 := fun j => by
      rw [add_assoc]
      exact twC_of_not_dvd τ hd (j + 1)
    simp only [e1, e2, mul_zero, Finset.sum_const_zero, sub_zero, norm_zero]
    exact norm_nonneg _
end ReciprocityTheory.ChartRestriction.L1
