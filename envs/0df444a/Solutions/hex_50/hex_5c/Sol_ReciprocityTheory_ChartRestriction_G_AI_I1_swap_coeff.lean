-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.swap_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:27:43.72752+00:00
-- url     : https://prove2.me/submissions/dd98e650-89ae-4d69-990c-5ac5db8135ca

import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_d5.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection
import Definitions.hex_8f.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_SwapLoc
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Theorems.hex_de.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_not_mem_of_mem_divSupp_swap
import Theorems.hex_08.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_isRelevant_of_le
import Theorems.hex_e6.hex_29.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_sum_ratDiv_eq
import Theorems.hex_1d.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_sum_eq_zero_of_not
import Theorems.hex_70.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_sum_eq_finsum
import Theorems.hex_d6.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_map_eq_zero_iff
import Theorems.hex_09.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_maximalIdeal_mem_minimalPrimes
import Theorems.hex_75.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_ringKrullDim_eq_two
import Theorems.hex_f4.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_exists_prime_comap_atPrime_quot
import Theorems.hex_c9.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_isLocData_atPrime_quot
import Theorems.hex_0f.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_length_quot_ne_top_of_mem_minimalPrimes
import Theorems.hex_b0.hex_d5.Thm_ReciprocityTheory_ChartRestriction_G_AI_len2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
open SwapLoc
open DivisorCycleSwap
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {V Z : Ideal (MRingOver F ι)} {n : ℕ} {f t : MRingOver F ι} {α β : K → ℕ}
    (hV : IsProjVarF V (n + 2)) (hf : IsMultiHomog f α) (ht : IsMultiHomog t β) (hfV : f ∉ V)
    (htV : t ∉ V) (hft : ∀ W ∈ divSupp V f, t ∉ W) :
    (ratDiv V f 1).sum (fun W m => m * ratDiv W t 1 Z) =
      (ratDiv V t 1).sum (fun W m => m * ratDiv W f 1 Z) := by
  classical
  haveI : V.IsPrime := hV.1.1
  have hft' : ∀ W ∈ divSupp V t, f ∉ W := fun W hW =>
    not_mem_of_mem_divSupp_swap (n := n + 1) hV hf ht hfV htV hft hW
  rw [sum_ratDiv_eq, sum_ratDiv_eq, Nat.cast_inj]
  by_cases hZ : IsRelevant Z ∧ Z ∈ (V ⊔ Ideal.span {f} ⊔ Ideal.span {t}).minimalPrimes
  · obtain ⟨hZr, hZm⟩ := hZ
    haveI : Z.IsPrime := hZm.1.1
    have hVZ : V ≤ Z := le_sup_left.trans (le_sup_left.trans hZm.1.2)
    haveI : (Z.map (Ideal.Quotient.mk V)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hVZ)
    have hZm' : Z ∈ (V ⊔ Ideal.span {t} ⊔ Ideal.span {f}).minimalPrimes := by
      rwa [sup_right_comm]
    have h := isLocData_atPrime_quot V Z hVZ
    have hex : ∀ Q : Ideal (MRingOver F ι), Q.IsPrime → V ≤ Q → Q ≤ Z →
        ∃ p : Ideal (Localization.AtPrime (Z.map (Ideal.Quotient.mk V))), p.IsPrime ∧
          p.comap (algebraMap (MRingOver F ι) _) = Q :=
      fun Q hQ hVQ hQZ => exists_prime_comap_atPrime_quot V Z Q hQ hVQ hQZ
    have hdim := h.ringKrullDim_eq_two hVZ hex hfV hZm
      (fun W hW hWZ => hft W ⟨hW, isRelevant_of_le hZr hWZ⟩)
    have hlen := length_quot_ne_top_of_mem_minimalPrimes _
      (h.maximalIdeal_mem_minimalPrimes (hex Z inferInstance hVZ le_rfl) hZm)
    have key := (len2 _ _ _ hdim (fun e => hfV ((h.map_eq_zero_iff hVZ f).mp e))
      (fun e => htV ((h.map_eq_zero_iff hVZ t).mp e)) hlen).2.2
    have e : ((∑ W ∈ (divSupp_finite V f).toFinset, divCycle V f W * divCycle W t Z : ℕ) : ℕ∞) =
        ((∑ W ∈ (divSupp_finite V t).toFinset, divCycle V t W * divCycle W f Z : ℕ) : ℕ∞) := by
      rw [sum_eq_finsum hZr hZm hfV, sum_eq_finsum hZr hZm' htV]
      exact key
    exact_mod_cast e
  · rw [sum_eq_zero_of_not hV hf ht hfV hft hZ,
      sum_eq_zero_of_not hV ht hf htV hft' (by rwa [sup_right_comm])]
end ReciprocityTheory.ChartRestriction.G.AI.I1
