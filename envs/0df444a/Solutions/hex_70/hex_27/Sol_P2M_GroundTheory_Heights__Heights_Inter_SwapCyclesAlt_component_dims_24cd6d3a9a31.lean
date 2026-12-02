-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_component_dims_24cd6d3a9a31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:41:56.686508+00:00
-- url     : https://prove2.me/submissions/1f315ba0-f574-406d-97ad-7063885f7099

import Mathlib
import Definitions.hex_f0.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwapCyclesArith
import Definitions.hex_49.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsSwap
import Definitions.hex_06.hex_48.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_NotRelevantOfDimZero
import Definitions.hex_f6.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemMinimalPrimesOfMemDivSuppDivSupp
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_9d.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSwapCycles
import Theorems.hex_39.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_mem_minimalPrimes_sup_0626960bf546
import Theorems.hex_6f.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_isRelevant_of_le_9723e06f73a7
import Theorems.hex_5b.hex_3f.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_dim_of_mem_minimalPrimes_45eaf6f19df9
import Theorems.hex_80.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_Inter_SwapCyclesAlt_not_mem_of_mem_divSupp_cec28e66e1a5
import Theorems.hex_08.hex_c2.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_DivisorCycleSwap_isRelevant_of_le
import Theorems.hex_75.hex_54.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_IsLocData_ringKrullDim_eq_two
import Theorems.hex_f4.hex_04.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_exists_prime_comap_atPrime_quot
import Theorems.hex_c9.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_SwapLoc_isLocData_atPrime_quot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
  ReciprocityTheory.ChartRestriction.G.AI.I1.SwapLoc
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
theorem _root_.solution {P U : Ideal (MRing ι)} [P.IsPrime] {s s' : MRing ι} {m : ℕ}
    (hP : ringKrullDim (MRing ι ⧸ P) = ((m + 2 : ℕ) : WithBot ℕ∞)) (hs : s ∉ P) (hs' : s' ∉ P)
    (hnc : ∀ W, W ∈ divSupp P s → W ∉ divSupp P s') (hUr : IsRelevant U)
    (hU : U ∈ (P ⊔ Ideal.span {s} ⊔ Ideal.span {s'}).minimalPrimes) :
    ringKrullDim (MRing ι ⧸ U) = (m : WithBot ℕ∞) ∧
      (U.map (Ideal.Quotient.mk P)).IsPrime ∧
      ∀ [(U.map (Ideal.Quotient.mk P)).IsPrime],
        ringKrullDim (Localization.AtPrime (U.map (Ideal.Quotient.mk P))) = 2 := by
  haveI : U.IsPrime := hU.1.1
  obtain ⟨W, hW, hWU⟩ :=
    Ideal.exists_minimalPrimes_le (le_sup_left.trans hU.1.2 : P ⊔ Ideal.span {s} ≤ U)
  have hWd : W ∈ divSupp P s := ⟨hW, isRelevant_of_le hUr hWU⟩
  haveI := hW.1.1
  have h1 := dim_of_mem_minimalPrimes (m := m + 1) hP hs hW
  have h2 := dim_of_mem_minimalPrimes h1 (not_mem_of_mem_divSupp hs' hnc hWd)
    (mem_minimalPrimes_sup hU hW hWU)
  have hPU : P ≤ U := le_sup_left.trans (le_sup_left.trans hU.1.2)
  refine ⟨h2, Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
    (by rw [Ideal.mk_ker]; exact hPU), fun {_} => ?_⟩
  have h := isLocData_atPrime_quot P U hPU
  have hex : ∀ Q : Ideal (MRing ι), Q.IsPrime → P ≤ Q → Q ≤ U →
      ∃ p : Ideal (Localization.AtPrime (U.map (Ideal.Quotient.mk P))), p.IsPrime ∧
        p.comap (algebraMap (MRing ι) _) = Q :=
    fun Q hQ hVQ hQZ => exists_prime_comap_atPrime_quot P U Q hQ hVQ hQZ
  exact h.ringKrullDim_eq_two hPU hex hs hU
    (fun W hW hWU => not_mem_of_mem_divSupp hs' hnc ⟨hW, isRelevant_of_le hUr hWU⟩)
end GroundTheory.Heights₂.Heights.Inter.SwapCyclesAlt
