-- Prove2me | solution 1 for GlobalTheory.ConsExists.consExist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:14:09.345494+00:00
-- url     : https://prove2.me/submissions/48759a77-a69c-4054-8ded-e26448071513

import Mathlib
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_0e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMonomialsSpan
import Definitions.hex_76.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfAbsIrreducibleStatement
import Definitions.hex_76.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanRepMatrixEqTopOfResidueSpanEqTopStatement
import Definitions.hex_22.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOrthogonalIdempotentsHeckeSpanRepStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetGenericSumMemHeckeAlgebraStatement
import Definitions.hex_51.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDetMemHeckeAlgebraOfHeckeSpanStatement
import Definitions.hex_c0.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDetPencilMemHeckeAlgebraStatement
import Definitions.hex_9d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentRankConstOfCharpolyInLocalFunctionsStatement
import Definitions.hex_bf.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockCharPolyEqCharpolyImageStatement
import Definitions.hex_c2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsHeckeSpanCorrectionDistinctEigenvaluesStatement
import Definitions.hex_dd.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankIdempotentBlockCharPolyOfProjectionStatement
import Definitions.hex_b9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankEqOfActsThroughFirstBlockStatement
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixRankMapFieldStatement
import Definitions.hex_24.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDecompositionBaseChangeStatement
import Definitions.hex_57.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInjectiveRootsOfNcardRootSetStatement
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDvrExtensionForMonicFamilyStatement
import Definitions.hex_b2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentBlockRootFactorsRankOneDomainStatement
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdOtherRootFactorsActionFirstCoordinateStatement
import Definitions.hex_87.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjOnCharValuesAndLengthQuotientStatement
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBlockActionStatement
import Definitions.hex_83.hex_96.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FactorizationConductorLeLocalLevel
import Definitions.hex_72.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanMapRepEqTop
import Definitions.hex_b3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterValuesInjectiveLength
import Theorems.hex_82.hex_c8.Thm_GlobalTheory_ConsExists_charZero_of_finite
import Theorems.hex_13.hex_4d.Thm_GlobalTheory_ConsExists_blockPol_map
import Theorems.hex_62.hex_03.Thm_GlobalTheory_ConsExists_overK_apply
import Theorems.hex_46.hex_90.Thm_GlobalTheory_ConsExists_choice_facts
import Theorems.hex_87.hex_f0.Thm_GlobalTheory_ConsExists_span_top
import Theorems.hex_68.hex_08.Thm_GlobalTheory_ConsExists_exists_choice
import Theorems.hex_94.hex_a3.Thm_GlobalTheory_ConsExists_blockPol_monic
import Theorems.hex_71.hex_6a.Thm_GlobalTheory_ConsExists_inRing_map
import Theorems.hex_df.hex_f6.Thm_GlobalTheory_ConsExists_charPolyIn_map
import Theorems.hex_3e.hex_e4.Thm_GlobalTheory_ConsExists_span_top_map
import Theorems.hex_b5.hex_18.Thm_GlobalTheory_ConsExists_two_le_r
import Theorems.hex_23.hex_c6.Thm_GlobalTheory_ConsExists_character_values_injective_length
import Theorems.hex_ea.hex_c4.Thm_GlobalTheory_ConsExists_exists_good
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8a.hex_ed.Thm_GlobalTheory_RootFactor_blockPol_map
import Theorems.hex_e9.hex_85.Thm_GlobalTheory_SpanIdem_overK_apply
import Theorems.hex_50.hex_60.Thm_GlobalTheory_T_block_mulVec_decomposition_map_of_decomposition
import Theorems.hex_d9.hex_70.Thm_GlobalTheory_T_exists_dvr_extension_for_monic_family
import Theorems.hex_25.hex_d8.Thm_GlobalTheory_T_rank_map_ringHom
import Theorems.hex_9f.hex_fd.Thm_P2M_GlobalTheory_T_exists_injective_roots_of_ncard_rootSet__e75328f6e667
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
noncomputable section
open GlobalTheory GlobalTheory.ConsExists
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (i : N.Loc)
namespace GlobalTheory.ConsExists
theorem _root_.solution : ConsExist N i := by
  intro rep ρ A _ _ _ _ _ _ _ TA repA ρA χA _ hE hS
  obtain ⟨hinj, hTO, hrep, hρ, hχ⟩ := hE
  haveI := charZero_of_finite (N.l i) A
  refine ⟨fun π hπ g0 hg L => ?_, fun g0 L eB e1 X0 h => ?_, fun π hπ g0 L eB e1 X0 hg hc hroot => ?_⟩
  · refine exists_choice (N.l i) (two_le_r R) hS hπ g0 (fun a b hab => ?_) L
    have := (character_values_injective_length N i hg).1 (x₁ := (a : ℕ) + 1) (by simp) (x₂ := (b : ℕ) + 1) (by simp) (by
      simp only
      rw [hχ _ (by omega) (by omega), hχ _ (by omega) (by omega)]
      exact congrArg _ hab)
    exact Fin.ext (by omega)
  · obtain ⟨B, i1, i2, i3, i4, h1, h2, h3⟩ := GlobalTheory.T.exists_dvr_extension_for_monic_family (N.l i) (ι := N.Z i × N.X i) R.t
      (fun p => blockPol (eB p.1 p.2) (X0 p.1 p.2)) (fun p => by
        have hc := (h p.1 p.1.2).2
        obtain ⟨hr, -, -, hX1, hX2, -⟩ := choice_facts hS.1 hS.2.2.2.1 hc
        exact blockPol_monic (congrFun hc.1.2.2.1 _) (hr _) (congrFun hX1 _) (congrFun hX2 _))
    exact ⟨B, i1, i2, i3, i4, h1, h2, fun π hπ x => h3 (⟨π, hπ⟩, x)⟩
  · obtain ⟨hrB, hr1, hX, hX1, hX2, e, hd, heB, hXπ⟩ := choice_facts hS.1 hS.2.2.2.1 hc
    obtain ⟨⟨hB, h1, hBB, h11, hB1, h1B⟩, -, -, hdist⟩ := hc
    let φ : FractionRing A →+* KK N i := IsFractionRing.lift (g := (toK N i).comp (algebraMap A (N.O i)))
      ((IsFractionRing.injective (N.O i) (KK N i)).comp hinj)
    have hφ : ∀ a : A, φ (toFr A a) = toK N i (algebraMap A (N.O i) a) := fun a =>
      IsFractionRing.lift_algebraMap _ a
    have hφM : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin k) A),
        (M.map (algebraMap A (N.O i))).map (toK N i) = (M.map (toFr A)).map φ := by
      intro k M
      ext a b
      exact (hφ _).symm
    obtain ⟨e', he'⟩ := GlobalTheory.T.block_mulVec_decomposition_map_of_decomposition φ e
    have hTT : ∀ f ∈ TA, (fun x => algebraMap A (N.O i) (f x)) ∈ N.T i := by
      intro f hf
      rw [← Subalgebra.mem_toSubmodule, hTO]
      exact Submodule.subset_span ⟨f, hf, rfl⟩
    obtain rfl : rep = fun x => mapRep (algebraMap A (N.O i)) (repA x) := funext hrep
    have hmul : ∀ {a b c : N.X i → Matrix (Fin R.nV) (Fin R.nV) A}, a * b = c →
        (fun x => (a x).map (algebraMap A (N.O i))) * (fun x => (b x).map (algebraMap A (N.O i))) =
          fun x => (c x).map (algebraMap A (N.O i)) := by
      rintro a b c rfl
      funext x
      simp [Matrix.map_mul]
    obtain ⟨S, s0, s1, s2, s3, hG⟩ := exists_good N i _ ρ π g0 hg
      (fun x => (eB x).map (algebraMap A (N.O i))) (fun x => (e1 x).map (algebraMap A (N.O i)))
      (fun x => (X0 x).map (algebraMap A (N.O i))) (charPolyIn_map hTT hS.2.2.2.1)
      (by rw [hρ π hπ]; exact span_top_map (span_top (hS.2.2.2.2.2.2.2 π hπ)))
      ⟨inRing_map hTT hB, inRing_map hTT h1, hmul hBB, hmul h11,
        (hmul hB1).trans (by funext x; simp), (hmul h1B).trans (by funext x; simp),
        fun x => by rw [hφM, GlobalTheory.T.rank_map_ringHom, hrB], fun x => by rw [hφM, GlobalTheory.T.rank_map_ringHom, hr1]⟩
      e' (by
        intro g u
        rw [hρ π hπ, overK_apply, overK_apply]
        have := he' ((mat (repA π) g).map (toFr A)) ((mat (ρA π) g).map (toFr A)) _ (hd g) u
        rw [← hφM, ← hφM] at this
        refine this.trans ?_
        congr 1
        funext c
        rw [hφ, hχ _ (by omega) (by omega)])
      (by
        intro u
        have := he' ((eB π).map (toFr A)) 0 (fun _ => 1) (fun u => by rw [heB]; simp) u
        rw [← hφM] at this
        simpa using this)
      (inRing_map hTT hX) (hmul hX1) (hmul hX2)
      (by
        intro u
        have := he' ((X0 π).map (toFr A)) 0 _ (fun u => by rw [hXπ]; simp; rfl) u
        rw [← hφM] at this
        refine this.trans ?_
        congr 1
        · simp
        · funext c
          rw [hφ, hχ _ (by omega) (by omega)])
      (fun x => by
        obtain ⟨α, hα⟩ := hroot x
        obtain ⟨β, hβ, hP⟩ := GlobalTheory.T.exists_injective_roots_of_ncard_rootSet' R.t _ α hinj (hdist x) hα
        exact ⟨β, hβ, by rw [← blockPol_map, hP]⟩)
    exact ⟨S, s0, congrFun s1, congrFun s2, congrFun s3, hG⟩
end GlobalTheory.ConsExists
