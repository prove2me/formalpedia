-- Prove2me | solution 1 for GlobalTheory.WeilM.integrable_pureA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:51:25.831257+00:00
-- url     : https://prove2.me/submissions/fe78a204-09e7-4fc7-a842-8b8cdcd517a8

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f7.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergWordL2Bound
import Definitions.hex_bd.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatIntegrable
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_e6.hex_25.Thm_GlobalTheory_Cusp_Cocompact_integrable
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_96.hex_dd.Thm_GlobalTheory_Grow_RapidDec_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_70.hex_62.Thm_GlobalTheory_Mass_IsFinProj_continuous
import Theorems.hex_da.hex_dc.Thm_GlobalTheory_Orb_HasOrbInt_smul_measure
import Theorems.hex_84.hex_04.Thm_GlobalTheory_Orb_IsCharFn_smul_measure
import Theorems.hex_b3.hex_d1.Thm_GlobalTheory_Orb_IsPseudoCoeff_smul_measure
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_SmVec_IsTest_integrable
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_5e.hex_07.Thm_GlobalTheory_UAut_IsConstTermOn_continuous
import Theorems.hex_48.hex_38.Thm_GlobalTheory_WeilAdm_HaarSplit_continuous_splitE
import Theorems.hex_e8.hex_a5.Thm_GlobalTheory_WeilAdm_HaarSplit_continuous_splitE_symm
import Theorems.hex_97.hex_ad.Thm_GlobalTheory_WeilAdm_HaarSplit_pureA_splitE
import Theorems.hex_29.hex_7d.Thm_GlobalTheory_WeilAdm_HaarSplit_volume_isAddHaar
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_73.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_integrable


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.WeilM
open scoped Classical
namespace GlobalTheory.WeilM
theorem _root_.solution {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
    (μ : @Measure (κ → AF F) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ)
    (f : SInf F κ) {g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ}
    (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    @Integrable _ _ _ _ (borel _) (pureA F f g) μ := by
  letI mA : MeasurableSpace (κ → AF F) := borel _
  haveI : BorelSpace (κ → AF F) := ⟨rfl⟩
  haveI : LocallyCompactSpace (AF F) := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele F
  haveI : SecondCountableTopology (AF F) := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  haveI := GlobalTheory.WeilAdm.HaarSplit.volume_isAddHaar F κ
  haveI : BorelSpace (κ → mixedEmbedding.mixedSpace F) := inferInstance
  haveI : LocallyCompactSpace (FiniteAdeleRing (𝓞 F) F) := GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele F
  haveI : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) := GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele F
  haveI : T2Space (FiniteAdeleRing (𝓞 F) F) := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  letI mY : MeasurableSpace (κ → FiniteAdeleRing (𝓞 F) F) := borel _
  haveI : BorelSpace (κ → FiniteAdeleRing (𝓞 F) F) := ⟨rfl⟩
  haveI : SigmaCompactSpace (κ → FiniteAdeleRing (𝓞 F) F) := sigmaCompactSpace_of_locallyCompact_secondCountable
  set ν : Measure (κ → FiniteAdeleRing (𝓞 F) F) := Measure.addHaar with hν
  haveI : MeasurableAdd (κ → mixedEmbedding.mixedSpace F) := ContinuousAdd.measurableAdd
  haveI : MeasurableAdd (κ → FiniteAdeleRing (𝓞 F) F) := ContinuousAdd.measurableAdd
  haveI : ν.IsAddHaarMeasure := by rw [hν]; infer_instance
  haveI := Measure.prod.instIsAddHaarMeasure (volume : Measure (κ → mixedEmbedding.mixedSpace F)) ν
  haveI hρ : Measure.IsAddHaarMeasure ((volume.prod ν).map (GlobalTheory.WeilAdm.HaarSplit.splitE F κ)) :=
    (GlobalTheory.WeilAdm.HaarSplit.splitE F κ).isAddHaarMeasure_map _ (GlobalTheory.WeilAdm.HaarSplit.continuous_splitE F κ)
      (GlobalTheory.WeilAdm.HaarSplit.continuous_splitE_symm F κ)
  let em : ((κ → mixedEmbedding.mixedSpace F) × (κ → FiniteAdeleRing (𝓞 F) F)) ≃ᵐ (κ → AF F) :=
    (Homeomorph.mk (GlobalTheory.WeilAdm.HaarSplit.splitE F κ).toEquiv (GlobalTheory.WeilAdm.HaarSplit.continuous_splitE F κ)
      (GlobalTheory.WeilAdm.HaarSplit.continuous_splitE_symm F κ)).toMeasurableEquiv
  have hgi : Integrable g ν := hg.1.continuous.integrable_of_hasCompactSupport hg.2
  have hρi : Integrable (pureA F f g) ((volume.prod ν).map (GlobalTheory.WeilAdm.HaarSplit.splitE F κ)) := by
    have e : ((volume.prod ν).map (GlobalTheory.WeilAdm.HaarSplit.splitE F κ)) = (volume.prod ν).map em := rfl
    rw [e, integrable_map_equiv em]
    have e2 : pureA F f g ∘ em = fun p => f p.1 * g p.2 := funext fun p =>
      GlobalTheory.WeilAdm.HaarSplit.pureA_splitE F κ f g p
    rw [e2]
    exact (f.integrable (μ := volume)).mul_prod hgi
  rw [Measure.isAddLeftInvariant_eq_smul μ ((volume.prod ν).map (GlobalTheory.WeilAdm.HaarSplit.splitE F κ))]
  exact hρi.smul_measure ENNReal.coe_ne_top
end GlobalTheory.WeilM
