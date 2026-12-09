-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcFc.mean_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:01:37.218993+00:00
-- url     : https://prove2.me/submissions/a95d198b-f153-4631-bccc-700a01b8d131

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_b8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilOperatorOneVariablePreservesSqNormOrthogonal
import Definitions.hex_7d.hex_d4.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_BoxIntegrals_MeanBlocks
import Theorems.hex_98.hex_d6.Thm_GlobalTheory_CompanionTheory_PcFc_MeanBlocks_blk_rat
import Theorems.hex_65.hex_97.Thm_GlobalTheory_CompanionTheory_PcFc_MeanBlocks_setIntegral_box
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_46.hex_1a.Thm_GlobalTheory_CompanionTheory_FourierN_isClosed_hermA
import Theorems.hex_03.hex_c6.Thm_GlobalTheory_CompanionTheory_HermVol_isClosed_hermA
import Theorems.hex_46.hex_76.Thm_GlobalTheory_CompanionTheory_HermVol_isCoLat_herm
import Theorems.hex_a1.hex_e4.Thm_GlobalTheory_CompanionTheory_PcFc_mean_transport
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_40.hex_e9.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_continuousOn
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_0d.hex_42.Thm_GlobalTheory_Eis_Conv_Bdd_prod
import Theorems.hex_e7.hex_c1.Thm_GlobalTheory_Eis_Conv_blk_rat
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_b9.hex_c3.Thm_GlobalTheory_MixModel_lattice_Mx
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_ae.hex_b8.Thm_GlobalTheory_SplitWeil_t2Space
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_79.hex_7b.Thm_GlobalTheory_WeilSliceUnit_isAddFundamentalDomain_prod
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_de.hex_69.Thm_ReciprocityTheory_L2DbarEstimates_Y_WeightedAtlas_SmoothFn_continuous
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CompanionTheory.PcFc.MeanBlocks
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.PcFc
theorem _root_.solution : ∀ {D : D7} {n ρ p : ℕ} (hn : ρ + p = n) (m : Meas D ρ p) {lam : Measure (hermA D n)} {𝓖 : Set (hermA D n)}, IsCovolOneH lam 𝓖 → ∀ {lp : Measure (hermA D p)} {𝓖p : Set (hermA D p)}, IsCovolOneH lp 𝓖p → ∀ Φ : hermA D n → ℂ, Continuous Φ → IsPer Φ → ∫ b in 𝓖, Φ b ∂lam = ∫ y in 𝓖p, ∫ x in m.𝓕, ∫ z in m.𝓖, Φ (bT hn z x y) ∂m.lz ∂m.μ ∂lp := by
  intro D n ρ p hn m lam 𝓖 hl lp 𝓖p hp Φ hΦ hper
  obtain ⟨hl1, hl2, hl3⟩ := hl
  obtain ⟨hp1, hp2, hp3⟩ := hp
  obtain ⟨hz1, hz2, hz3⟩ := m.hz
  obtain ⟨hx1, hx2, hx3⟩ := m.hμ
  have lat := fun a b => (open GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf in lattice_Mx D a b)
  haveI : ∀ a b, IsTopologicalAddGroup (Mx D a b) := fun a b => (lat a b).1
  haveI : ∀ a b, LocallyCompactSpace (Mx D a b) := fun a b => (lat a b).2.1
  haveI : ∀ a b, SecondCountableTopology (Mx D a b) := fun a b => (lat a b).2.2.1
  haveI : ∀ a b, T2Space (Mx D a b) := fun a b => (lat a b).2.2.2.1
  haveI : ∀ a b, BorelSpace (Mx D a b) := fun a b => ⟨rfl⟩
  haveI : ∀ r, IsTopologicalAddGroup (hermA D r) := fun r => inferInstance
  haveI : ∀ r, BorelSpace (hermA D r) := fun r => Subtype.borelSpace _
  haveI : ∀ r, SecondCountableTopology (hermA D r) := fun r => Topology.IsInducing.subtypeVal.secondCountableTopology
  haveI : ∀ r, T2Space (hermA D r) := fun r => Topology.IsEmbedding.subtypeVal.t2Space
  haveI : ∀ r, LocallyCompactSpace (hermA D r) := fun r => (GlobalTheory.CompanionTheory.HermVol.isClosed_hermA (D := D) (r := r)).locallyCompactSpace
  have cH : ∀ r, Countable (ratHerm D r) := fun r => by
    haveI : DiscreteTopology (ratHerm D r) := (GlobalTheory.CompanionTheory.HermVol.isCoLat_herm (D := D) (r := r)).1
    haveI : SecondCountableTopology (ratHerm D r) := Topology.IsInducing.subtypeVal.secondCountableTopology
    exact TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  haveI := cH n
  haveI : Countable ((ratHerm D p).prod ((ratMx D ρ p).prod (ratHerm D ρ))) :=
    Function.Injective.countable (f := fun u => (⟨blk hn u.1, (blk_rat hn u.1).2 u.2⟩ : ratHerm D n))
      fun u v h => Subtype.ext ((blk hn).injective (congrArg Subtype.val h))
  obtain ⟨K, hK, hcov⟩ := (GlobalTheory.CompanionTheory.HermVol.isCoLat_herm (D := D) (r := n)).2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  have hb : ∀ b, ‖Φ b‖ ≤ C := fun b => by
    obtain ⟨γ, hγ, hk⟩ := hcov b
    rw [← hper γ hγ b]
    exact hC _ hk
  haveI : (m.μ.prod m.lz).IsAddHaarMeasure := inferInstance
  haveI : (lp.prod (m.μ.prod m.lz)).IsAddHaarMeasure := inferInstance
  have hin : m.μ.prod m.lz (m.𝓕 ×ˢ m.𝓖) = 1 := by rw [Measure.prod_prod, hx3, hz3, one_mul]
  have hc : Continuous fun u => Φ (blk hn u) := hΦ.comp (blk hn).continuous
  have key := mean_transport _ (ratHerm D n) (blk hn) (blk_rat hn) (lp.prod (m.μ.prod m.lz)) lam
    (GlobalTheory.WeilSliceUnit.isAddFundamentalDomain_prod hp2 (GlobalTheory.WeilSliceUnit.isAddFundamentalDomain_prod hx2 hz2)) hl2
    (by rw [Measure.prod_prod, hp3, hin, one_mul]) hl3 Φ hper
  rw [← key, setIntegral_box lp _ hp3 hin _ hc fun u => hb _]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact setIntegral_box m.μ m.lz hx3 hz3 (fun v => Φ (blk hn (y, v))) (hc.comp (continuous_const.prodMk continuous_id))
    fun u => hb _
end GlobalTheory.CompanionTheory.PcFc
