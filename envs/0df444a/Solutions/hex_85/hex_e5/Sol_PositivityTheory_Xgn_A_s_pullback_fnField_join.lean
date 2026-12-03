-- Prove2me | solution 1 for PositivityTheory.Xgn.A_s_pullback.fnField_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T03:47:29.624152+00:00
-- url     : https://prove2.me/submissions/44e788d9-ca6a-4885-aec6-65834295cfef

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_f0.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleFiniteSupport
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_3d.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PComponentDim
import Definitions.hex_9a.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDvrConeDimTrdeg
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_69.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinBirationalJoin
import Definitions.hex_50.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultiProjectivePrimeIntersectionStatement
import Definitions.hex_0a.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FieldExtensionIntersectionInvarianceStatement
import Definitions.hex_28.hex_ea.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSPullback
import Theorems.hex_dc.hex_e8.Thm_PositivityTheory_Xgn_A_s_pullback_chartRing_mem
import Theorems.hex_dd.hex_04.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BirationalJoin_segreVec_update_3762d61b9f62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mcIdeal joinCoord bcCoord pullDeg liftVar fnField modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_s_pullback
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω]
  [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}
  {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type}
omit [IsDomain O] [IsDiscreteValuationRing O] [DecidableEq K]
namespace PositivityTheory.Xgn.A_s_pullback
theorem _root_.solution {y : (Σ k, ι k) → Ω} {y' : (Σ k, ι' k) → Ω} (hy : ∀ k, ∃ i, y ⟨k, i⟩ ≠ 0)
    (hy' : ∀ k, ∃ i, y' ⟨k, i⟩ ≠ 0) (hb : IsBirationalJoin O y y') :
    fnField O (joinCoord y y') = fnField O y := by
  choose c hc using hy
  choose c' hc' using hy'
  have hc0 : segreVec y c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hc k
  have main : ∀ (k : K') (i j : ι' k), y' ⟨k, i⟩ / y' ⟨k, j⟩ ∈ fnField O y := by
      intro k i j
      by_cases hj : y' ⟨k, j⟩ = 0
      · rw [hj, div_zero]
        exact zero_mem _
      have hR : ∏ l ∈ Finset.univ \ {k}, y' ⟨l, c' l⟩ ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ => hc' l
      have h2 : segreVec y' (Function.update c' k j) ≠ 0 := by
        rw [BirationalJoin.segreVec_update]
        exact mul_ne_zero hj hR
      obtain ⟨a, ha, b, hb', hb0, e⟩ := hb c hc0 (Function.update c' k i) _ h2
      rw [BirationalJoin.segreVec_update, BirationalJoin.segreVec_update] at e
      have : y' ⟨k, i⟩ / y' ⟨k, j⟩ = a / b := by
        rw [div_eq_div_iff hj hb0]
        apply mul_right_cancel₀ hR
        linear_combination e
      rw [this]
      exact div_mem (chartRing_mem y c ha) (chartRing_mem y c hb')
  apply le_antisymm
  · refine Subfield.closure_le.mpr ?_
    rintro _ (⟨a, rfl⟩ | ⟨⟨k | k, i, j⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨⟨k, i, j⟩, rfl⟩)
    · exact main k i j
  · refine Subfield.closure_le.mpr ?_
    rintro _ (⟨a, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨⟨.inl k, i, j⟩, rfl⟩)
end PositivityTheory.Xgn.A_s_pullback
