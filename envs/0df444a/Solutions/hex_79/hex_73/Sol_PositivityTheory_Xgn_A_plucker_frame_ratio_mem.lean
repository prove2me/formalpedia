-- Prove2me | solution 1 for PositivityTheory.Xgn.A_plucker_frame.ratio_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:21:10.156319+00:00
-- url     : https://prove2.me/submissions/0bf7ada2-d02a-4e02-a46a-53f3961ebd79

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_68.hex_5e.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XMinorGraded
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_97.hex_a5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPluckerFrame
import Theorems.hex_70.hex_fe.Thm_PositivityTheory_Xgn_A_plucker_frame_ne_zero_of_mseg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_plucker_frame
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
open ReciprocityTheory.ChartRestriction.G.Geo (div_mem_chartRing)
namespace PositivityTheory.Xgn.A_plucker_frame
theorem _root_.solution {O Ω : Type} [CommRing O] [Field Ω] [Algebra O Ω] {K : Type} [Fintype K]
    {ι : K → Type} (y : (Σ k, ι k) → Ω) (s : ∀ k, ι k) (hs : mseg y s ≠ 0) (k : K) (i : ι k) :
    y ⟨k, i⟩ / y ⟨k, s k⟩ ∈ chartRing O (mseg y) s := by
  classical
  have hall : ∀ k', y ⟨k', s k'⟩ ≠ 0 := fun k' => ne_zero_of_mseg y s hs k'
  have key : mseg y (Function.update s k i) / mseg y s = y ⟨k, i⟩ / y ⟨k, s k⟩ := by
    unfold mseg
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ (fun k' => y ⟨k', s k'⟩) (Finset.mem_univ k)]
    have hrest : ∏ x ∈ Finset.univ.erase k, y ⟨x, Function.update s k i x⟩ =
        ∏ x ∈ Finset.univ.erase k, y ⟨x, s x⟩ :=
      Finset.prod_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    have hne : ∏ x ∈ Finset.univ.erase k, y ⟨x, s x⟩ ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x _ => hall x
    rw [hrest, Function.update_self]
    have hk := hall k
    field_simp
  rw [← key]
  exact Algebra.subset_adjoin ⟨_, rfl⟩
end PositivityTheory.Xgn.A_plucker_frame
