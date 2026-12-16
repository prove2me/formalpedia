-- Prove2me | solution 1 for GlobalTheory.FinPl.SuppShift.exists_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:47:55.57154+00:00
-- url     : https://prove2.me/submissions/0eaa5704-e018-49c3-9a3a-320d1b684825

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFlatMapVacuumAtGoodPlace
import Definitions.hex_a0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualSplitComponentIsLatticeStabilizerEq
import Definitions.hex_70.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeIndicatorOnSplitHalfEqHalfIndicator
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_6b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyIncAMulMemIntAt
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_a2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionSelfDualWittSplitAtPlaceStatement
import Definitions.hex_d3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSeStatement
import Definitions.hex_e6.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProof
import Theorems.hex_77.hex_4d.Thm_GlobalTheory_FinPl_SuppShift_smul_latO
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_FinPl_SuppShift_int_of_idem
import Theorems.hex_1d.hex_4a.Thm_GlobalTheory_FinPl_SuppShift_heisO_zero
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_3c.hex_3c.Thm_GlobalTheory_FinPl_AeUnit_inv_smul_singleV_mem
import Theorems.hex_18.hex_5f.Thm_GlobalTheory_FinPl_LatMem_latO_mxAt
import Theorems.hex_1f.hex_3b.Thm_GlobalTheory_FinPl_placeIdem_acts
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_37.hex_55.Thm_GlobalTheory_LatVac_evalV_singleV_ne
import Theorems.hex_b7.hex_8a.Thm_GlobalTheory_LatVac_evalV_singleV_same
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_62.hex_d9.Thm_GlobalTheory_OrientedHeis_heisO_zero
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_85.hex_f8.Thm_GlobalTheory_SplitHeckeLabel_evalV_singleV_ne
import Theorems.hex_b8.hex_00.Thm_GlobalTheory_SplitHeckeLabel_evalV_singleV_same
import Theorems.hex_86.hex_11.Thm_GlobalTheory_SplitScalar_heisO_zero
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_22.hex_10.Thm_GlobalTheory_VacLoc_heisO_zero
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_89.hex_c2.Thm_GlobalTheory_WeilVacMove_heisO_zero
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_1a.hex_7c.Thm_PI_FinKW_evalV_singleV_ne
import Theorems.hex_7a.hex_aa.Thm_PI_FinKW_evalV_singleV_same
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.SuppShift
variable {D : D7}
set_option maxHeartbeats 800000
namespace GlobalTheory.FinPl.SuppShift
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {LS : Lat S} {LT : Lat T} (hS : IsSelfDualC S LS)
    (hT : IsSelfDualC T LT) {v : Pl D} (hv : Tame D v) {f : WO S T → ℂ} (hf : Vac ψ S T LS LT (· = v) f) :
    ∃ a b : AE D, a + b = 1 ∧ ∀ u ∈ latO S T (LS : Set _) (LT : Set _) (· = v),
      heisO ψ S T (a • u) f = f ∧ heisO ψ S T (b • u) f = f := by
  rcases hv.2 with h2 | ⟨e, ε, he, hε, hsum⟩
  · refine ⟨1, 0, add_zero _, fun u hu => ⟨?_, by rw [zero_smul, heisO_zero]⟩⟩
    have h2' : ((2 : ℤ) : 𝓞 D.host.F) ∉ v.asIdeal := by exact_mod_cast h2
    have hint := AeUnit.inv_smul_singleV_mem v 2 h2'
    set α : Af D.host.F := ((2 : ℤ) : D.host.F)⁻¹ • singleV D.host.F v 1 with hα
    have hw : finPart D (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E)) ∈ intAE D :=
      AddSubgroup.subset_closure ⟨α, hint, 1, rfl⟩
    have hpl : IsPlaceIdem D v (pairA D.host.F 0 (singleV D.host.F v 1)) :=
      ⟨_, rfl, GlobalTheory.LatVac.evalV_singleV_same _ _, fun w hw => GlobalTheory.LatVac.evalV_singleV_ne _ v w hw⟩
    have hαα : α + α = singleV D.host.F v 1 := by
      rw [hα, ← add_smul, show ((2 : ℤ) : D.host.F)⁻¹ + ((2 : ℤ) : D.host.F)⁻¹ = 1 by push_cast; norm_num, one_smul]
    have hww : pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) + pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) =
        algebraMap (AF D.host.F) (AE D) (pairA D.host.F 0 (singleV D.host.F v 1)) := by
      rw [← TensorProduct.add_tmul, ← hαα]
      change _ = pairA D.host.F 0 (α + α) ⊗ₜ[D.host.F] (1 : D.host.E)
      congr 1
      exact Prod.ext (add_zero _) rfl
    have h := hf.2.1 _ (smul_latO hS hT hw hu)
    have e2 : 2 • ((pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E) : AE D) • u) = (1 : AE D) • u := by
      rw [two_smul, ← add_smul, hww, one_smul]
      ext i j
      exact ((placeIdem_acts D v _ hpl).1 _).1 (LatMem.latO_mxAt hu i j)
    rwa [e2] at h
  · have hce : cA D e * cA D e = cA D e := by rw [← RingHom.map_mul, he.1]
    have he' : IsSplitIdem D (cA D e) :=
      ⟨hce, by rw [cA_cA, mul_comm]; exact he.2.1, v, ε, hε, by rw [cA_cA, add_comm]; exact hsum⟩
    refine ⟨e, 1 - e, by ring, fun u hu => ⟨?_, ?_⟩⟩
    · refine hf.2.2 e he _ (smul_latO hS hT (int_of_idem he.1) hu) fun i j => ?_
      change e * (e * u i j) = e * u i j
      rw [← mul_assoc, he.1]
    · have e2 : (1 - e) • u = cA D e • u := by
        ext i j
        have h := ((placeIdem_acts D v _ hε).1 _).1 (LatMem.latO_mxAt hu i j)
        rw [← hsum] at h
        rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, sub_mul, one_mul, sub_eq_iff_eq_add', ← add_mul, h]
      rw [e2]
      refine hf.2.2 _ he' _ (smul_latO hS hT (int_of_idem hce) hu) fun i j => ?_
      change cA D e * (cA D e * u i j) = cA D e * u i j
      rw [← mul_assoc, hce]
end GlobalTheory.FinPl.SuppShift
