-- Prove2me | solution 1 for GlobalTheory.LevChiRead.typePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:00:21.297874+00:00
-- url     : https://prove2.me/submissions/d6374e9d-4503-415b-a8c3-7d6bb656d5ea

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterApplyEqLevelFunctionSwap
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
import Definitions.hex_43.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameKeepsMatricesSplitPlaceReductionLocalStatement
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceResidueMapEqReductionStatement
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicLevelCharacterEqTwistLevelCharacter
import Theorems.hex_6e.hex_b4.Thm_GlobalTheory_LevChiRead_detRed
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_0e.hex_fd.Thm_Formalism_IndefR_NX_intLift_of_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_05.hex_95.Thm_Formalism_L2_DIV_upper_block_val_submatrix
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ee.hex_76.Thm_GlobalTheory_T_frameKeepsMatrices_splitPlace_reduction_local
import Theorems.hex_c5.hex_62.Thm_GlobalTheory_T_split_place_residue_map_eq_reduction
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MtRead
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.LevChiRead
open Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LevChiRead
theorem _root_.solution {V : HSp D} {n : ℕ} {hF : D.host.F = maximalRealSubfield D.host.E} {P : principalLevelFrame.RowPsi V n}
    (hP : IdFrame hF P) (hn : V.rank = n) {κ : GAf D.host.E n} (hκ : κ ∈ ReciprocityTheory.Aut.Umax D.host.E n)
    (s : ReciprocityTheory.Aut.SplitPlace D.host.E) (w : Pl D.host.E) (hw : s.w = w) (q : ℕ) (hq : q.Prime)
    (red : s.v.adicCompletionIntegers (maximalRealSubfield D.host.E) →+* ZMod q) (iso : ZMod q ≃+* kP w)
    (r r' : ℕ) (hrr : r' = r) (hrn : r ≤ n) (hrV : r' ≤ V.rank)
    (hb : redFn (1 : GL (Fin V.rank) (Lev.EAf D)) w (Lev.finE V (P.ψ κ)) ∈ blockTri (blk2 r')) :
    (∀ a c : Fin r, iso (NX.redMat s.v red (NX.topR hrn (NX.locM s κ)) a c) =
      ((upperLeftBlock hrV (redFn (1 : GL (Fin V.rank) (Lev.EAf D)) w (Lev.finE V (P.ψ κ))) : GL (Fin r') (kP w)) :
        Matrix (Fin r') (Fin r') (kP w)) (Fin.cast hrr.symm a) (Fin.cast hrr.symm c)) ∧
    ∃ x : (ZMod q)ˣ, red (NX.intLift s.v (NX.detT r (NX.locM s κ))) = x ∧
      iso x = ((dBlk (blk2 r') 1 (redFn (1 : GL (Fin V.rank) (Lev.EAf D)) w (Lev.finE V (P.ψ κ))) : (kP w)ˣ) : kP w) := by
  subst hw hrr
  have hred := (GlobalTheory.T.frameKeepsMatrices_splitPlace_reduction_local D V n hF P hP hn κ).2 s hκ
  refine ⟨fun a c => ?_, ?_⟩
  · rw [upper_block_val_submatrix hrV hb]
    obtain ⟨hint, hiff⟩ := hred (Fin.castLE hrV a) (Fin.castLE hrV c)
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective
      (((redFn (1 : GL (Fin V.rank) (Lev.EAf D)) s.w (Lev.finE V (P.ψ κ)) : GL (Fin V.rank) (kP s.w)) :
        Matrix (Fin V.rank) (Fin V.rank) (kP s.w)) (Fin.castLE hrV a) (Fin.castLE hrV c))
    have hv := (hiff u).2 hu.symm
    show iso (red (NX.intLift s.v (NX.locM s κ (Fin.cast hn (Fin.castLE hrV a)) (Fin.cast hn (Fin.castLE hrV c))))) = _
    rw [Formalism.IndefR.NX.intLift_of_mem _ _ hint]
    exact ((GlobalTheory.T.split_place_residue_map_eq_reduction D.host.E s q hq red iso ⟨_, hint⟩ u).1 hv).trans hu
  · obtain ⟨hint, u, hu, hd⟩ := detRed hP hn r' hκ s hb
    have h1 : iso (red (NX.intLift s.v (NX.detT r' (NX.locM s κ)))) =
        ((dBlk (blk2 r') 1 (redFn (1 : GL (Fin V.rank) (Lev.EAf D)) s.w (Lev.finE V (P.ψ κ))) : (kP s.w)ˣ) : kP s.w) := by
      rw [Formalism.IndefR.NX.intLift_of_mem _ _ hint, hd]
      exact (GlobalTheory.T.split_place_residue_map_eq_reduction D.host.E s q hq red iso ⟨_, hint⟩ u).1 hu
    refine ⟨Units.map iso.symm.toRingHom.toMonoidHom
      (dBlk (blk2 r') 1 (redFn (1 : GL (Fin V.rank) (Lev.EAf D)) s.w (Lev.finE V (P.ψ κ)))), ?_, ?_⟩
    · rw [Units.coe_map, ← h1]
      exact (iso.symm_apply_apply _).symm
    · rw [Units.coe_map]
      exact iso.apply_symm_apply _
end GlobalTheory.LevChiRead
