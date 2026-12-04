-- Prove2me | solution 1 for GlobalTheory.IwahoriRel.relation_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T17:12:20.182765+00:00
-- url     : https://prove2.me/submissions/835fa692-85ea-4b86-b642-af26d1586124

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_49.hex_45.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ExponentSeparation
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleAdmissibleDecomposableCompEquiv
import Definitions.hex_34.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleIrreducibleTorusCharacters
import Theorems.hex_3e.hex_1a.Thm_GlobalTheory_IwahoriRel_hasTrace_eq_zero
import Theorems.hex_e7.hex_b8.Thm_GlobalTheory_IwahoriRel_hasTrace_eq_of_equiv
import Theorems.hex_e3.hex_9a.Thm_GlobalTheory_IwahoriRel_cosetInd_mul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_3f.hex_4e.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_charSum
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_ac.hex_a1.Thm_GlobalTheory_AutMult_toFin_coe
import Theorems.hex_51.hex_f4.Thm_GlobalTheory_AutMult_toFin_coe_inf
import Theorems.hex_cf.hex_72.Thm_GlobalTheory_AutMult_toInf_coe
import Theorems.hex_99.hex_d5.Thm_GlobalTheory_AutMult_toInf_coe_fin
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_AutMult_toRep_apply
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_be.hex_f7.Thm_GlobalTheory_Cusp_Cocompact_measure_ne_top
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_5c.hex_f4.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IwahoriDoubleCosets_deltaB_pos
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_Orb_SplitAt_isCompact_iwahori
import Theorems.hex_c4.hex_41.Thm_GlobalTheory_Orb_SplitAt_isOpen_iwahori
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_48.hex_22.Thm_GlobalTheory_SmGL_IwahoriOnto_isCompact_iwahori
import Theorems.hex_8a.hex_09.Thm_GlobalTheory_SmGL_IwahoriOnto_isOpen_iwahori
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.AutMult.toFin_coe
attribute [local simp] GlobalTheory.AutMult.toFin_coe_inf
attribute [local simp] GlobalTheory.AutMult.toInf_coe
attribute [local simp] GlobalTheory.AutMult.toInf_coe_fin
attribute [local simp] GlobalTheory.AutMult.toRep_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.IwahoriRel
open GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep
open GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.ExponentSeparationTwistedDiscreteSeries ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {r : ℕ}
variable (k r)
namespace GlobalTheory.IwahoriRel
theorem _root_.solution (hI : IwahoriTrace) (hE : ExponentsSeparate) (ϖ : kˣ)
    (hϖ : valuation k (ϖ : k) = uniformizer k)
    [MeasurableSpace (GL (Fin r) k)] [BorelSpace (GL (Fin r) k)] (μ : Measure (GL (Fin r) k)) [μ.IsHaarMeasure]
    (n : ℕ) (N : Fin n → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]
    (π : ∀ i, Representation ℂ (GL (Fin r) k) (N i)) (hirr : ∀ i, (π i).IsIrreducible)
    (hadm : ∀ i, IsAdmissible (π i)) (d : Fin n → ℂ)
    (hd : ∀ t ∈ strictCone ϖ r, ∀ b : Fin n → ℂ,
      (∀ i, HasTrace μ (π i) (GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.cosetInd t) (b i)) → ∑ i, d i * b i = 0)
    (f : GL (Fin r) k → ℂ) (hf : ∀ x ∈ iwahori k (Fin r), ∀ g, f (x * g) = f g)
    (b : Fin n → ℂ) (hb : ∀ i, HasTrace μ (π i) f (b i)) : ∑ i, d i * b i = 0 := by
  classical
  obtain ⟨hDom, hTF⟩ := hI k r
  have hex := fun i => hTF μ (N i) (π i) (hadm i)
  choose hfd htr E hEx hEtr using hex

  let P : Finset (Fin n) := Finset.univ.filter fun i => fixed (π i) (iwahori k (Fin r)) ≠ ⊥
  let iso : Fin n → Fin n → Prop := fun i j => Nonempty ((π i).Equiv (π j))
  have iso_symm : ∀ {i j}, iso i j → iso j i := fun ⟨e⟩ => ⟨e.symm⟩
  have iso_trans : ∀ {i j l}, iso i j → iso j l → iso i l := fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩
  have hne : ∀ i ∈ P, (P.filter fun j => iso j i).Nonempty := fun i hi =>
    ⟨i, Finset.mem_filter.2 ⟨hi, ⟨Representation.Equiv.refl _⟩⟩⟩
  let rep : Fin n → Fin n := fun i => if hi : i ∈ P then (P.filter fun j => iso j i).min' (hne i hi) else i
  have rep_spec : ∀ i ∈ P, rep i ∈ P ∧ iso (rep i) i := fun i hi => by
    have := Finset.min'_mem _ (hne i hi)
    simp only [rep, dif_pos hi]
    exact Finset.mem_filter.1 this
  have rep_eq : ∀ i ∈ P, ∀ j ∈ P, iso i j → rep i = rep j := fun i hi j hj h => by
    have e : (P.filter fun l => iso l i) = P.filter fun l => iso l j :=
      Finset.filter_congr fun l _ => ⟨fun h' => iso_trans h' h, fun h' => iso_trans h' (iso_symm h)⟩
    simp only [rep, dif_pos hi, dif_pos hj]
    congr 1
  let R : Finset (Fin n) := P.image rep
  have hRP : ∀ j ∈ R, j ∈ P ∧ rep j = j := fun j hj => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨h1, h2⟩ := rep_spec i hi
    exact ⟨h1, rep_eq _ h1 _ hi h2⟩
  let D : Fin n → ℂ := fun j => ∑ i ∈ P with rep i = j, d i

  have hsum : ∀ w : Fin n → ℂ, (∀ i ∉ P, w i = 0) → (∀ i ∈ P, w i = w (rep i)) →
      ∑ i, d i * w i = ∑ j ∈ R, D j * w j := by
    intro w h0 h1
    rw [← Finset.sum_subset (Finset.subset_univ P) (fun i _ hi => by rw [h0 i hi, mul_zero]),
      Finset.sum_congr rfl (g := fun i => d i * w (rep i)) fun i hi => by rw [h1 i hi],
      ← Finset.sum_fiberwise_of_maps_to (g := rep) (t := R) (fun i hi => Finset.mem_image_of_mem rep hi)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [D, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(Finset.mem_filter.1 hi).2]
  have hcontr : ∀ t ∈ strictCone ϖ r, Contracts t := by
    rintro t ⟨a, ha, rfl⟩
    exact hDom ϖ hϖ a ha.antitone
  have hvol : (μ.real (iwahori k (Fin r) : Set (GL (Fin r) k)) : ℂ) ≠ 0 := by
    have h1 := (GlobalTheory.SmGL.IwahoriOnto.isOpen_iwahori k (Fin r)).measure_pos μ ⟨1, one_mem _⟩
    have h2 := (GlobalTheory.SmGL.IwahoriOnto.isCompact_iwahori k (Fin r)).measure_ne_top (μ := μ)
    exact_mod_cast (ENNReal.toReal_pos h1.ne' h2).ne'

  have hrel : ∀ t ∈ strictCone ϖ r, ∑ j ∈ R, D j * charSum (E j) t = 0 := by
    intro t ht
    have hc0 : (μ.real (iwahori k (Fin r) : Set (GL (Fin r) k)) : ℂ) * ((deltaB t : ℂ))⁻¹ ≠ 0 :=
      mul_ne_zero hvol (inv_ne_zero (by exact_mod_cast (deltaB_pos t).ne'))
    have htr' : ∀ i, HasTrace μ (π i) (GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets.cosetInd t)
        ((μ.real (iwahori k (Fin r) : Set (GL (Fin r) k)) : ℂ) * ((deltaB t : ℂ))⁻¹ * charSum (E i) t) :=
      fun i => hEtr i t (hcontr t ht)
    have h0 := hd t ht _ htr'
    rw [hsum _ (fun i hi => hasTrace_eq_zero (fun x hx g => cosetInd_mul t hx g) (by simpa [P] using hi) (htr' i))
      (fun i hi => hasTrace_eq_of_equiv (rep_spec i hi).2.some.symm (htr' i) (htr' (rep i)))] at h0
    rw [← mul_right_inj' hc0, mul_zero, ← h0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

  have hD : ∀ j ∈ R, D j = 0 := by
    let σ : Fin R.card → Fin n := fun l => (R.equivFin.symm l).1
    have hσR : ∀ l, σ l ∈ R := fun l => (R.equivFin.symm l).2
    have hσinj : Function.Injective σ := fun l l' h => R.equivFin.symm.injective (Subtype.ext h)
    have key := hE k ϖ hϖ r R.card (fun l => N (σ l)) (fun l => π (σ l)) (fun l => hirr _) (fun l => hadm _)
      (fun l l' hll' => ⟨fun e => hll' (hσinj (by
          rw [← (hRP _ (hσR l)).2, ← (hRP _ (hσR l')).2]
          exact rep_eq _ (hRP _ (hσR l)).1 _ (hRP _ (hσR l')).1 ⟨e⟩))⟩)
      (fun l => by simpa [P] using (hRP _ (hσR l)).1)
      (fun l => E (σ l)) (fun l χ => ((hEx (σ l)).2 χ).symm) (fun l => D (σ l)) (fun t ht => by
        have := hrel t ht
        rw [← Finset.sum_coe_sort R, ← Equiv.sum_comp R.equivFin.symm] at this
        exact this)
    intro j hj
    have := key (R.equivFin ⟨j, hj⟩)
    simpa [σ] using this
  rw [hsum b (fun i hi => hasTrace_eq_zero hf (by simpa [P] using hi) (hb i))
    (fun i hi => hasTrace_eq_of_equiv (rep_spec i hi).2.some.symm (hb i) (hb (rep i)))]
  exact Finset.sum_eq_zero fun j hj => by rw [hD j hj, zero_mul]
end GlobalTheory.IwahoriRel
