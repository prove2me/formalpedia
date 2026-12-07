-- Prove2me | solution 1 for GlobalTheory.KAvgApprox.avg_rapid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:07:57.762533+00:00
-- url     : https://prove2.me/submissions/fffecf78-9c7c-49a7-bde1-e4d2c66cd56d

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_af.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableOnOfRapidDec
import Definitions.hex_b2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGrowthOfThetaSquareIntegrable
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Definitions.hex_1c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TypeAtOfDiscreteSeries
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsGrowthSobNeTopOfIsAutFunSm
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_56.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GrowthSobZeroNeTop
import Definitions.hex_ae.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactFiniteApproxIdentity
import Definitions.hex_7a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompactCoverIffRapidDecOne
import Definitions.hex_b2.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsKFiniteIteratedCompactAverageApprox
import Theorems.hex_35.hex_c2.Thm_P2M_GlobalTheory_KAvgApprox_famSpan_cont__9f1f963de567
import Theorems.hex_7f.hex_cf.Thm_P2M_GlobalTheory_KAvgApprox_famSpan_sm__b37d90bb9d32
import Theorems.hex_a2.hex_bc.Thm_P2M_GlobalTheory_KAvgApprox_famSpan_Rder__b41dc4733201
import Theorems.hex_a8.hex_1b.Thm_GlobalTheory_KAvgApprox_rapidDec_avg_famSpan
import Theorems.hex_99.hex_11.Thm_Formalism_BasicNotions_DGamMink_smooth
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_Unfold_topGroupHA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e4.hex_df.Thm_Formalism_REAL_compact_haar_holds
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_b3.Thm_GlobalTheory_Chain_LiftReg_Tame_congr
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_a1.hex_00.Thm_GlobalTheory_Grow_IsQuotIntL1_left
import Theorems.hex_53.hex_06.Thm_GlobalTheory_Grow_RapidDec_decay
import Theorems.hex_83.hex_27.Thm_GlobalTheory_Grow_RapidDec_left
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_LowTypeDetermined_conj_inv_mem
import Theorems.hex_91.hex_88.Thm_GlobalTheory_Mem_Lift_IsMod_rder
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_83.hex_3c.Thm_GlobalTheory_Osc_smooth
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem
import Theorems.hex_c5.hex_24.Thm_GlobalTheory_PointAtPlaceHom_comm_of_mem
import Theorems.hex_d6.hex_cb.Thm_GlobalTheory_SeriesToClosure_continuous_conjK
import Theorems.hex_a1.hex_9a.Thm_GlobalTheory_Size_RapidDecSm_rapidDec
import Theorems.hex_6a.hex_32.Thm_GlobalTheory_Size_RapidDecSm_rder
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5b.hex_a1.Thm_GlobalTheory_T_compactAverage_smoothFamily_closedUnderDerivatives
import Theorems.hex_4a.hex_fb.Thm_GlobalTheory_TypeSum_K_le_UJ
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_TypeSum_toMK_mem_K
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_35.hex_d3.Thm_P2M_GlobalTheory_Grow_ModGrowth__left_ad4ff7802fa8
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.Grow GlobalTheory.Size
open scoped ENNReal Topology Matrix
open GlobalTheory GlobalTheory.KAvgApprox
open Formalism.REAL GlobalTheory.TypeSum GlobalTheory.Mem.AutSpace GlobalTheory.PointAtPlaceHom GlobalTheory.Mem.RealTranslate GlobalTheory.RealAverage
namespace GlobalTheory.KAvgApprox
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D), IsInfFam θ → ∀ (V : HSp D) (τ : D.what₂.Tau) (ε : Fin V.rank → Bool) (P : Matrix (Fin V.rank) (Fin V.rank) ℂ), IsUnit P → Pᴴ * Formalism.REAL.Jm ε * P = gramAt D V τ → ∀ e : Formalism.REAL.KG ε → ℂ, Continuous e → ∀ f : GA D V → ℂ, GlobalTheory.Size.RapidDecSm θ V f → GlobalTheory.Size.RapidDecSm θ V (GlobalTheory.SeriesToClosure.avg θ V τ ε P e f) := by
  intro D θ hθ V τ ε P hP hJ e he f hf
  haveI : IsTopologicalGroup (GA D V) := Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.Unfold.topGroupHA _ _
  haveI : IsProbabilityMeasure (muK ε) := (compact_haar_holds V.rank ε).1
  set κ : KG ε → Matrix (Fin V.rank) (Fin V.rank) ℂ := fun k => P⁻¹ * toMK k * P with hκdef
  have hκ : Continuous κ := GlobalTheory.SeriesToClosure.continuous_conjK (ε := ε) (P := P)
  have hU : ∀ k, κ k ∈ Formalism.QuantumDeterminants.UH (gramAt D V τ) := fun k =>
    GlobalTheory.LowTypeDetermined.conj_inv_mem hP hJ (K_le_UJ (toMK_mem_K k))
  set 𝒟 : Set (GA D V → ℂ) := {ψ | GlobalTheory.Size.RapidDecSm θ V ψ}
  have h𝒟 : ∀ ψ ∈ 𝒟, Continuous ψ ∧ ψ ∈ SmFun θ V := fun ψ h => ⟨h.cont, h.smooth⟩
  have h𝒟' : ∀ ψ ∈ 𝒟, RapidDec V ψ ∧ ψ ∈ SmFun θ V := fun ψ h => ⟨h.rapidDec, h.smooth⟩
  have hR : ∀ ψ ∈ 𝒟, ∀ τ' X, X ∈ lieAt V τ' → Rder θ V τ' X ψ ∈ 𝒟 := fun ψ h τ' X hX => h.rder hX
  set F0 : KG ε → GA D V → ℂ := fun k x => e k * f (x * atTau θ V τ (κ k))
  have hF0 : F0 ∈ famSpan θ V τ κ 𝒟 := Submodule.subset_span ⟨e, he, f, hf, rfl⟩
  have FAM := GlobalTheory.T.compactAverage_smoothFamily_closedUnderDerivatives D θ hθ V (KG ε) (muK ε) (famSpan θ V τ κ 𝒟) (famSpan_cont' hθ hκ hU h𝒟)
    (famSpan_sm' hθ hU h𝒟) (famSpan_Rder' hθ hκ hU h𝒟 hR) F0 hF0
  have hwords : ∀ l : List (D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ), (∀ p ∈ l, p.2 ∈ lieAt V p.1) →
      (fun k => l.foldr (fun p g => Rder θ V p.1 p.2 g) (F0 k)) ∈ famSpan θ V τ κ 𝒟 := by
    intro l hl
    induction l with
    | nil => exact hF0
    | cons p l ih =>
      exact famSpan_Rder' hθ hκ hU h𝒟 hR _ (ih fun q hq => hl q (List.mem_cons_of_mem _ hq)) p.1 p.2
        (hl p List.mem_cons_self)
  have hA : GlobalTheory.SeriesToClosure.avg θ V τ ε P e f = fun x => ∫ k, F0 k x ∂(muK ε) := rfl
  have h0 := rapidDec_avg_famSpan hθ hκ hU h𝒟' hF0
  rw [hA]
  refine { left := h0.1, level := ?_, cont := FAM.1, smooth := FAM.2.1, decay := fun l hl => ?_ }
  · obtain ⟨U, hUo, hk⟩ := hf.level
    refine ⟨U, hUo, fun u hu hfu g => ?_⟩
    show ∫ k, e k * f (g * u * atTau θ V τ (κ k)) ∂(muK ε) = ∫ k, e k * f (g * atTau θ V τ (κ k)) ∂(muK ε)
    congr 1
    funext k
    rw [mul_assoc, ← comm_of_mem V (atTau_mem (θ := θ) V τ (κ k)) hfu, ← mul_assoc, hk u hu hfu]
  · have e2 : GlobalTheory.Size.rWord θ V l (fun x => ∫ k, F0 k x ∂(muK ε)) =
        fun x => ∫ k, l.foldr (fun p g => Rder θ V p.1 p.2 g) (F0 k) x ∂(muK ε) := FAM.2.2.1 l hl
    rw [e2]
    exact rapidDec_avg_famSpan hθ hκ hU h𝒟' (hwords l hl)
end GlobalTheory.KAvgApprox
