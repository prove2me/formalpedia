-- Prove2me | solution 1 for PositivityTheory.Xgn.A_join_model.isModelOver_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:53:59.671229+00:00
-- url     : https://prove2.me/submissions/801b1071-a1ac-48d8-bfd8-c14a0aaf9295

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_9f.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinJoinTwoModels
import Definitions.hex_0c.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PConeTrdegFnField
import Definitions.hex_cf.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PAdjoinTrdegAdd
import Definitions.hex_15.hex_43.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_X_join_model
import Theorems.hex_e2.hex_1d.Thm_PositivityTheory_Xgn_A_join_model_comap_eq_ker
import Theorems.hex_b4.hex_dc.Thm_PositivityTheory_Xgn_A_join_model_dim_eq
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_30.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_isModelOver_iff_72f2abf14dfc
import Theorems.hex_99.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_mcIdeal_eq_pointIdeal_dc408f6410cc
import Theorems.hex_1e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDim_isMultiProjPrime_pointIdeal_058978c6cf77
import Theorems.hex_3a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_JoinTwoModels_exists_ne_zero_6aec105870c0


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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_join_model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace PositivityTheory.Xgn.A_join_model
theorem _root_.solution (y : (Σ k, ι k) → Ω) (d : ℕ) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsModelOver O (mcIdeal O y) d ↔
      Nonempty K ∧ (∀ k, ∃ i, y ⟨k, i⟩ ≠ 0) ∧ Function.Injective (algebraMap O Ω) ∧
        (Algebra.trdeg O (Algebra.adjoin O (fnField O y : Set Ω))).toENat = d := by
  have key : ∀ T : ℕ∞, ((T + ((1 + Fintype.card K : ℕ) : ℕ∞) : ℕ∞) : WithBot ℕ∞) =
      ((d + 1 + Fintype.card K : ℕ) : WithBot ℕ∞) ↔ T = d := by
    intro T
    have e : ((d + 1 + Fintype.card K : ℕ) : WithBot ℕ∞) =
        (((d : ℕ∞) + ((1 + Fintype.card K : ℕ) : ℕ∞) : ℕ∞) : WithBot ℕ∞) := by
      rw [add_assoc, ← Nat.cast_add]; rfl
    rw [e, WithBot.coe_inj]
    exact ⟨fun h => WithTop.add_right_cancel (ENat.natCast_ne_top _) h, fun h => by rw [h]⟩
  constructor
  · intro h
    have hy := JoinTwoModels.exists_ne_zero y h
    rw [BundleExamples.mcIdeal_eq_pointIdeal, BundleExamples.isModelOver_iff] at h
    have hinj : Function.Injective (algebraMap O Ω) := by
      rw [RingHom.injective_iff_ker_eq_bot, ← comap_eq_ker y]
      exact h.2.noTorsion
    refine ⟨h.1, hy, hinj, (key _).1 ?_⟩
    rw [← dim_eq hinj y hy]
    exact h.2.dim
  · rintro ⟨hK, hy, hinj, hT⟩
    rw [BundleExamples.mcIdeal_eq_pointIdeal, BundleExamples.isModelOver_iff]
    refine ⟨hK, GenericProjClosureDim.isMultiProjPrime_pointIdeal (R := O) _ hy, ?_, ?_⟩
    · rw [comap_eq_ker]; exact (RingHom.injective_iff_ker_eq_bot _).1 hinj
    · rw [dim_eq hinj y hy]
      exact (key _).2 hT
end PositivityTheory.Xgn.A_join_model
