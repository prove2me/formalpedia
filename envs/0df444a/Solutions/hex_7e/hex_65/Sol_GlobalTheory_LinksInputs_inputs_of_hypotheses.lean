-- Prove2me | solution 1 for GlobalTheory.LinksInputs.inputs_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:50:34.882454+00:00
-- url     : https://prove2.me/submissions/a1da4c2c-85d9-464b-9323-cc2e03a1f4bb

import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcFiniteAndSchurMult
import Definitions.hex_67.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumOrientedExists
import Definitions.hex_76.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepVecExists
import Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapMulInv
import Definitions.hex_0a.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EasyInputs
import Definitions.hex_29.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOKAll
import Definitions.hex_35.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActRep
import Definitions.hex_d6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDatumFixesLatticeVacuaAtInertPlacesStatement
import Definitions.hex_c4.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDatumRealDerivativeFockVectorsAllStatement
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockPolynomialVectorsOfSmoothThetaStableStatement
import Definitions.hex_45.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChainStepVectorsAndAdjointVectorsAreThetaStatement
import Definitions.hex_15.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinksAnalyticHypothesesOfWeilRepHarishChandra
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_93.hex_88.Thm_Formalism_IndefR_Eqv_fundDomExists_holds
import Theorems.hex_d9.hex_7c.Thm_Formalism_IndefR_Eqv_measFDExists_holds
import Theorems.hex_57.hex_a5.Thm_Formalism_IndefR_Eqv_measLevDefExists_holds
import Theorems.hex_3c.hex_87.Thm_Formalism_IndefR_WeilFull_weilExistsFull_of
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_38.hex_7a.Thm_GlobalTheory_FockTheta_ptStable
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_6c.hex_ba.Thm_GlobalTheory_Mem_EasyInputs_easy_inputs
import Theorems.hex_f2.hex_07.Thm_GlobalTheory_Mem_LevelOK_levOK_all
import Theorems.hex_95.hex_c4.Thm_GlobalTheory_Member_LatSelfDual_selfDual
import Theorems.hex_8b.hex_4c.Thm_GlobalTheory_Member_vacuum_oriented_exists
import Theorems.hex_44.hex_6f.Thm_GlobalTheory_MultAction_actRep
import Theorems.hex_e3.hex_ce.Thm_GlobalTheory_MultFinite_hcFinite_and_schurMult
import Theorems.hex_3e.hex_89.Thm_GlobalTheory_PlaceDatum_stepVecExists
import Theorems.hex_ee.hex_05.Thm_GlobalTheory_PlaceVec_thPVecExists
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_e5.hex_08.Thm_GlobalTheory_T_chainStepVectors_and_adjointVectors_areTheta
import Theorems.hex_02.hex_0d.Thm_GlobalTheory_T_fockPolynomialVectors_of_smoothTheta_stable
import Theorems.hex_51.hex_fd.Thm_GlobalTheory_T_weilDatum_realDerivative_fockVectors_all
import Theorems.hex_9a.hex_4d.Thm_GlobalTheory_T_weil_datum_fixes_lattice_vacua_at_inert_places
import Theorems.hex_17.hex_20.Thm_GlobalTheory_ThetaSchur_schur
import Theorems.hex_6e.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOrthogonality_selfDual
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LinksInputs
namespace GlobalTheory.LinksInputs
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationUnitaryPair → GlobalTheory.Published.DiscreteSeriesExists →
    GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → ∀ D : D7, Inputs D := by
  intro hW _ hH hC D
  obtain ⟨hcart, hsd, hsp, hdim, hpet, hsm⟩ := GlobalTheory.Mem.EasyInputs.easy_inputs D
  exact
    { weil := Formalism.IndefR.WeilFull.weilExistsFull_of (hW D) (GlobalTheory.T.weil_datum_fixes_lattice_vacua_at_inert_places D) (GlobalTheory.T.weilDatum_realDerivative_fockVectors_all D)
      vac := GlobalTheory.Member.vacuum_oriented_exists D
      stepVec := GlobalTheory.PlaceDatum.stepVecExists D
      thPVec := GlobalTheory.PlaceVec.thPVecExists D
      ptStable := GlobalTheory.T.fockPolynomialVectors_of_smoothTheta_stable D
      cartan := hcart
      selfDual := hsd
      vecTheta := GlobalTheory.T.chainStepVectors_and_adjointVectors_areTheta D
      measFD := Formalism.IndefR.Eqv.measFDExists_holds D
      measDef := Formalism.IndefR.Eqv.measLevDefExists_holds D
      fund := Formalism.IndefR.Eqv.fundDomExists_holds D
      sp := hsp
      lev := GlobalTheory.Mem.LevelOK.levOK_all D
      hc := fun V _ S θ M J χ => (GlobalTheory.MultFinite.hcFinite_and_schurMult hH hC D θ V S M J χ 0 ∅).1
      schur := fun V _ S θ M J χ μ 𝓕 => (GlobalTheory.MultFinite.hcFinite_and_schurMult hH hC D θ V S M J χ μ 𝓕).2
      pet := hpet
      sm := hsm
      dim := hdim
      act := GlobalTheory.MultAction.actRep D }
end GlobalTheory.LinksInputs
