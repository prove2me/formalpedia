-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_SemilocResidueFibreDim_proof_db2017bd1b30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:17:06.911182+00:00
-- url     : https://prove2.me/submissions/45ede4fc-5119-4adc-8c40-7dd99a8eac0c

import Mathlib
import Definitions.hex_20.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StSemilocResidueFibreDim
import Definitions.hex_28.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreDivSupp
import Definitions.hex_ee.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsMoreTail
import Definitions.hex_ac.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiProjPrimeImageZ
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_46.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocResidueFibreDim
import Theorems.hex_78.hex_58.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_imageVar_red_4af7b137111e
import Theorems.hex_f0.hex_be.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_isMultiHomog_rename_075ef48305ef
import Theorems.hex_fa.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_isMultiProjPrime_imageZ_0db714e0a18b
import Theorems.hex_a6.hex_01.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_isMultiProjPrime_red_334bae5bc886
import Theorems.hex_da.hex_16.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointVertical_ringKrullDim_red_100298646605
import Theorems.hex_81.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_natCast_mem_of_charOf
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 PointVertical
namespace GroundTheory.Heights₂.Heights.Inter
namespace SemilocResidueFibreDim
theorem _root_.solution (hFD : FibreDivSupp.Statement) (hDim : FibreDimStatement)
    (hAI : FibreDimensionZero.Statement) : SemilocResidueFibreDim.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' n s α W hv hP' hZ hs hsP hW W' hW' G'
  classical
  have hsW : s ∈ W := hW.1.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))
  have hsW' : rename v s ∈ W' := by
    have h : s ∈ imageZ v W' := hW'.2.2 ▸ hsW
    exact h
  have hD' : W' ∈ divSupp P' (rename v s) := ((hFD K ι K' ι' κ v P' n s α W hv hP' hZ hs hsP hW W').1 ⟨hW', hsW'⟩).1
  have hsec' : IsSectionOn P' (HermLine.sqMetric (ι := ι') (Function.extend κ α 0)) (rename v s) :=
    ⟨Function.extend κ α 0, fun _ => rfl, isMultiHomog_rename hv hs, hsP⟩
  have hsec : IsSectionOn (imageZ v P') (HermLine.sqMetric (ι := ι) α) s := ⟨α, fun _ => rfl, hs, hsP⟩
  have hA' := divSuppArith K' ι' P' n _ _ W' hP' hsec' hD'
  have hA := divSuppArith K ι (imageZ v P') n _ _ W hZ hsec hW
  have hdW : ringKrullDim (MRing ι ⧸ W) = ((n + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    by_cases hh : IsHorizontal W
    · exact (hA.1 hh).2.2.2
    · exact (hA.2 hh).2.2
  by_cases hh' : IsHorizontal W'
  · have hh : IsHorizontal W := by
      unfold IsHorizontal at hh' ⊢
      rw [← hh', ← hW'.2.2]
      ext z
      simp [imageZ, Ideal.mem_comap]
    have hW'a : IsArithVar W' (n + 0) := hA'.1 hh'
    have hWa : IsArithVar (imageZ v W') n := hW'.2.2 ▸ hA.1 hh
    exact hDim K ι K' ι' κ v W' n 0 G' hv hW'a hWa
  · obtain ⟨hW'm, hpr, hdW'⟩ := hA'.2 hh'
    set p := charOf W' with hpdef
    have : Fact p.Prime := ⟨hpr⟩
    have hpW' : ((p : ℕ) : MRing ι') ∈ W' := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.natCast_mem_of_charOf W'
    have hpW : ((p : ℕ) : MRing ι) ∈ W := by
      rw [← hW'.2.2]
      show rename v ((p : ℕ) : MRing ι) ∈ W'
      simpa using hpW'
    have hWm : IsMultiProjPrime W := hW'.2.2 ▸ isMultiProjPrime_imageZ hv hW'm
    have hWp : IsProjVarF (W'.map (red p)) n :=
      ⟨isMultiProjPrime_red p hW'm hpW', by rw [ringKrullDim_red p hpW', hdW']⟩
    have hVi : IsProjVarF (imageVar (ZMod p) v (W'.map (red p))) n := by
      rw [imageVar_red p v hpW', hW'.2.2]
      exact ⟨isMultiProjPrime_red p hWm hpW, by rw [ringKrullDim_red p hpW, hdW]⟩
    exact hAI K ι K' ι' κ v p W' n hv hpW' hWp hVi G'
end SemilocResidueFibreDim
end GroundTheory.Heights₂.Heights.Inter
