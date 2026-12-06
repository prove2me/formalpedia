-- Prove2me | solution 1 for GlobalTheory.TrOpTensor.opTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:20:20.235813+00:00
-- url     : https://prove2.me/submissions/63c68dc2-2e04-4c7d-96fd-6d7dcd285c78

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_9e.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitePartActDiscreteSeriesHomFactorwiseStatement
import Definitions.hex_6e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdmissibleRepHasTraceFiniteAdelicPureTensorFunct
import Definitions.hex_3f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarEqRestrictedProductMeasureUnitaryFiniteAdeliStatement
import Definitions.hex_23.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralFiniteIndicatorSmulArchFunctionStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralContinuousMultilinearMapPiMeasureStatement
import Definitions.hex_e4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIndicatorProjFinSmul
import Theorems.hex_99.hex_d7.Thm_GlobalTheory_TrOpTensor_exists_sum_indicator
import Theorems.hex_46.hex_34.Thm_GlobalTheory_TrOpTensor_integralOp_eq_sum
import Theorems.hex_ab.hex_e4.Thm_GlobalTheory_TrOpTensor_measure_eq_of_isFinMeas
import Theorems.hex_44.hex_9e.Thm_GlobalTheory_TrOpTensor_integral_indicator_projFin_smul
import Theorems.hex_87.hex_16.Thm_GlobalTheory_TrOpTensor_integral_pi_dsRep
import Theorems.hex_18.hex_e5.Thm_GlobalTheory_TrOpTensor_apply_homFinDS
import Theorems.hex_34.hex_08.Thm_GlobalTheory_TrOpTensor_locallyConstant_smul
import Theorems.hex_7d.hex_8c.Thm_GlobalTheory_TrOpTensor_finFn_toFin
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_35.hex_f5.Thm_GlobalTheory_AdelicU_IsRestrictedProd_eventually_eq_one
import Theorems.hex_44.hex_80.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_arch
import Theorems.hex_38.hex_65.Thm_GlobalTheory_AdelicU_IsRestrictedProd_haar_loc
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_06.hex_c1.Thm_GlobalTheory_OpTrace_IsUnitaryRep_isRepOp
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_Orb_continuous_archCoord
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd
import Theorems.hex_ee.hex_78.Thm_GlobalTheory_Orb_continuous_of_mem_ccSmooth
import Theorems.hex_f7.hex_45.Thm_GlobalTheory_Orb_isUnitaryRep_dsRep
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_Orb_tensor_mem_ccAd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_72.hex_25.Thm_GlobalTheory_RealWeil_IsHeis_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S
noncomputable section
open GlobalTheory GlobalTheory.TrOpTensor
namespace GlobalTheory.TrOpTensor
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (μa : ∀ w, Measure (GArch D.sp.cm.sig V.gram w)) (μf : ∀ v, Measure (GLoc D.sp.cm.sig V.gram v)) (μ : Measure (GA D V)), IsRestrictedProd D.sp.cm.sig V.gram (frameLat V) μa μf μ → ∀ ν, IsFinMeas V μf ν → ∀ fa ff, (∀ w, fa w ∈ CcArch D.sp.cm.sig V.gram w) → IsFinFamily D.sp.cm.sig V.gram (frameLat V) ff → ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (GfC V) W), GlobalTheory.PRep.IsSmooth σ → ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (π : GA D V →* (H →L[ℂ] H)), IsUnitaryRep π → ∀ T ∈ homFinDS σ M π ⊤, ∀ A, GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.IsIntegralOp ν σ (finFn V ff) A → ∀ w y, repOp π μ (tensor D.sp.cm.sig V.gram fa ff) (T w y) = T (A w) fun τ => repOp (dsRep M τ) (μa (placeOf D τ)) (fa (placeOf D τ)) (y τ) := by
  intro D V S M μa μf μ hμ ν hν fa ff hfa hff W _ _ σ hσ H _ _ _ π hπ T hT A hA w y
  have := hμ.haar
  have := hμ.haar_arch
  have := hμ.haar_loc
  have hfc : ∀ w', Continuous (fa w') := fun w' =>
    continuous_of_mem_ccSmooth (continuous_archCoord _ _ w') (hfa w')
  have hfs : ∀ w', HasCompactSupport (fa w') := fun w' => (hfa w').1
  have hD := fun τ => (isUnitaryRep_dsRep M τ).isRepOp (μ := μa (placeOf D τ)) (hfc (placeOf D τ)) (hfs (placeOf D τ))
  obtain ⟨hcf, hcs⟩ := continuous_of_mem_ccAd (tensor_mem_ccAd hfa hff)
  have hR := hπ.isRepOp (μ := μ) hcf hcs
  obtain ⟨hlc, hcF⟩ := locallyConstant_smul V hff hσ w
  obtain ⟨s, hs, hsum⟩ := exists_sum_indicator _ hlc hcF
  obtain ⟨νF, hνF⟩ := (existsUnique_isRestrictedProdFin D.sp.cm.sig V.gram (frameLat V) μf
    hμ.eventually_eq_one).exists
  have := hν.1
  set F : GfC V → W := fun h => finFn V ff h • σ h w with hF
  have hfin : ∀ r ∈ s, ν (F ⁻¹' {r}) ≠ ⊤ := fun r hr =>
    ((measure_mono subset_closure).trans_lt (hs r hr).2.measure_lt_top).ne
  have hAw := integralOp_eq_sum ν σ (finFn V ff) A hA w s
    (fun r hr => ⟨(hs r hr).1.measurableSet, hfin r hr⟩) hsum
  set a : W → (∀ w', GArch D.sp.cm.sig V.gram w') → H := fun r x =>
    (∏ w', fa w' (x w')) • T r (fun τ => dsRep M τ (x (placeOf D τ)) (y τ)) with ha
  have hsf : ∀ w', SigmaFinite (μa w') := fun w' => inferInstance
  have hpi := fun r => integral_pi_dsRep M μa (T r) fa y fun τ => (hD τ (y τ)).1
  set B : W → Set (GFin D.sp.cm.sig V.gram) := fun r => (finPtsEquiv D.sp.cm.sig V.gram) ⁻¹' (F ⁻¹' {r}) with hB
  have hBm : ∀ r ∈ s, MeasurableSet (B r) := fun r hr =>
    ((hs r hr).1.preimage (finPtsEquiv D.sp.cm.sig V.gram).continuous).measurableSet
  have hνB : ∀ r ∈ s, νF (B r) = ν (F ⁻¹' {r}) := fun r hr =>
    (measure_eq_of_isFinMeas V hνF hν _ (hs r hr).2).symm
  have hBf : ∀ r ∈ s, νF (B r) ≠ ⊤ := fun r hr => by rw [hνB r hr]; exact hfin r hr
  have hL := fun r (hr : r ∈ s) => integral_indicator_projFin_smul V hμ hνF (B r) (hBm r hr) (hBf r hr) (a r) (hpi r).1
  have hpt : ∀ g : GA D V, tensor D.sp.cm.sig V.gram fa ff g • π g (T w y) =
      ∑ r ∈ s, (B r).indicator (fun _ => (1 : ℂ)) (projFin D.sp.cm.sig V.gram g) •
        a r (fun w' => projArch D.sp.cm.sig V.gram w' g) := by
    intro g
    rw [apply_homFinDS hT, tensor, ← finFn_toFin, mul_smul, ← ContinuousMultilinearMap.smul_apply,
      ← LinearMap.map_smul, hsum, map_sum, ContinuousMultilinearMap.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul, ContinuousMultilinearMap.smul_apply, smul_comm]
    rfl
  rw [(hR (T w y)).2, integral_congr_ae (.of_forall hpt), integral_finset_sum _ fun r hr => (hL r hr).1,
    hAw, map_sum, ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [(hL r hr).2, (hpi r).2, map_smul, ContinuousMultilinearMap.smul_apply, hνB r hr, Complex.coe_smul]
  congr 2
  funext τ
  exact ((hD τ (y τ)).2).symm
end GlobalTheory.TrOpTensor
