-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CkPullBirat.rootTerm_relabel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T04:10:35.309864+00:00
-- url     : https://prove2.me/submissions/f49cc157-9246-4f8a-961d-037b84099396

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Definitions.hex_3f.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinPull
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_09.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChain
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_f8.hex_5c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRelabelBundle
import Definitions.hex_00.hex_15.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBaseExtension
import Theorems.hex_fd.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_classNum_perm
import Theorems.hex_68.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_CkPullBirat_classList_map_perm
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_54.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinDivCycle_map_rename_eq_cffd3f481ca9
import Theorems.hex_77.hex_44.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_classNum_map_fc925925eead
import Theorems.hex_be.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_divCycle_map_c216e6b34abc
import Theorems.hex_e4.hex_12.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_idealEquiv_apply_ed453f3bd221
import Theorems.hex_55.hex_45.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_map_rename_eq_b2ed89479a26
import Theorems.hex_06.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_plainPairNumber_classNum_perm_2e9b26700be7
import Theorems.hex_37.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_idealEquiv_apply_240b37bfc4da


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CkPullBirat
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (restrictChart)
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  (e : K₁ ≃ K₂) (σ : (Σ k, ι₁ k) ≃ (Σ k, ι₂ k))
namespace GlobalTheory.CompanionTheory.Ar.CkPullBirat
theorem _root_.solution (hσ : ∀ v, (σ v).1 = e v.1) (P : Ideal (MRing ι₁ O)) {n : ℕ}
    (x : Fin n → K₂ → ℤ) (G : MvPolynomial (Fin n) ℤ) {S : Type} (cls : S → K₂ → ℤ)
    (μ : S →₀ ℕ) (a : O) :
    cycEval (fun W => classNum x G (classList cls μ) W) (divCycle (P.map (rename σ)) (C a)) =
      cycEval (fun W => classNum (fun i => x i ∘ e) G (classList (fun s => cls s ∘ e) μ) W)
        (divCycle P (C a)) := by
  rw [PairNumberRelabel.map_rename_eq]
  unfold cycEval
  rw [← finsum_comp_equiv (PairNumberRelabel.idealEquiv (R := O) σ)]
  refine finsum_congr fun W => ?_
  rw [PairNumberRelabel.idealEquiv_apply, ← rename_C σ a, PairNumberRelabel.divCycle_map σ e hσ]
  beta_reduce
  rw [PairNumberRelabel.classNum_map e σ hσ, classNum_perm _ _ (classList_map_perm cls e μ)]
end GlobalTheory.CompanionTheory.Ar.CkPullBirat
