-- Prove2me | solution 2 for GlobalTheory.DownEigen.downEig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T05:41:16.042875+00:00
-- url     : https://prove2.me/submissions/f9172b37-9cd9-4d57-a280-c9f53df756c4

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_50.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ParamsEx
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_GaussianBinomialClosedForm
import Definitions.hex_12.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftGoodProjectorIntertwinesMatchedHecke
import Definitions.hex_3d.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaFormEigenMemSinglePart
import Definitions.hex_d6.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaVacuumHeckeIdentitySplitPlace
import Definitions.hex_b8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalThetaCorrespondenceInertPlaceOfHowe
import Definitions.hex_aa.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HyperspecialFixesAllChainVacuaAtInertPrime
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplittingCharactersUnramifiedOffLevels
import Definitions.hex_0e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperspecialFixesVacuaGoodInertPlace
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OntoPartAtOfZeroOrInjAt
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
import Definitions.hex_3b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightCocharacterEqOfGoodPlaces
import Definitions.hex_ff.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchurConstantsExistOnChainOfCuspRapidDecay
import Definitions.hex_51.hex_8f.Def_Formalism_LocalToGlobal_JointCharacters_LocEMulLocE
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CardKerSubspacesAndHeckePolyOfConvolution
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_7b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DownwardThetaLiftEigenformIsEigenform
import Theorems.hex_16.hex_9f.Thm_P2M_GlobalTheory_DownEigen_tri_solve__fb79ead23e33
import Theorems.hex_17.hex_25.Thm_GlobalTheory_DownEigen_hkF_evC
import Theorems.hex_c6.hex_c6.Thm_GlobalTheory_DownEigen_postOn_hk_splitC
import Theorems.hex_c9.hex_df.Thm_GlobalTheory_DownEigen_exists_split_data
import Theorems.hex_4a.hex_79.Thm_GlobalTheory_DownEigen_diag_ne_zero
import Theorems.hex_cd.hex_f1.Thm_P2M_GlobalTheory_DownEigen_dualC_dualC__f2e26f8951fc
import Theorems.hex_45.hex_2f.Thm_P2M_GlobalTheory_DownEigen_scalar_of_split__bb1c2c2cbbd5
import Theorems.hex_af.hex_51.Thm_P2M_GlobalTheory_DownEigen_thF_match__3220b72cd562
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_52.hex_72.Thm_Formalism_IndefR_Mult_mem_partFull
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_2e.hex_7a.Thm_Formalism_L2_Theta_r_odd
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_cd.hex_23.Thm_GlobalTheory_ConjScalar_OnePart_good_conj
import Theorems.hex_54.hex_ce.Thm_GlobalTheory_ConjScalar_OnePart_postOn_hk_single
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_55.hex_67.Thm_GlobalTheory_FinWeilO_IsLatRep_inert
import Theorems.hex_f2.hex_60.Thm_GlobalTheory_FinWeilO_IsLatRep_split
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_FixAllGood_unrPl_chrTh
import Theorems.hex_77.hex_fc.Thm_GlobalTheory_FockBasisMatrix_diag_ne_zero
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_Hk3_CorrInert_sphCorr_of_inert
import Theorems.hex_7c.hex_14.Thm_GlobalTheory_Hk3_LabDet_mem_partFull
import Theorems.hex_72.hex_08.Thm_GlobalTheory_Hk3_LabDet_mult_lev
import Theorems.hex_21.hex_71.Thm_GlobalTheory_Hk3_LabDet_sum_rRep
import Theorems.hex_a9.hex_34.Thm_GlobalTheory_Hk3_SplitMatch_match_split
import Theorems.hex_e5.hex_f8.Thm_GlobalTheory_Hk3_SplitMatch_unr
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_1c.hex_ba.Thm_GlobalTheory_LevOp_level_operators
import Theorems.hex_2c.hex_80.Thm_GlobalTheory_LiftOntoCompare_offS_iff_good
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_00.hex_0b.Thm_GlobalTheory_SphConj_conjPl_conjPl
import Theorems.hex_17.hex_50.Thm_GlobalTheory_SphLabelOps_SameDC_symm
import Theorems.hex_8a.hex_f8.Thm_GlobalTheory_SphLabelOps_SameDC_trans
import Theorems.hex_6d.hex_53.Thm_GlobalTheory_T_spherical_label_operators_on_hyperspecial_fixed_vectors
import Theorems.hex_c0.hex_46.Thm_GlobalTheory_T_splittingCharacters_unramified_offLevels
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_96.hex_df.Thm_GlobalTheory_VacFixInert_r_odd
import Theorems.hex_38.hex_c3.Thm_GlobalTheory_VacFixInert_vacFix_of_inert
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
noncomputable section
open GlobalTheory GlobalTheory.DownEigen
open Formalism.IndefR GlobalTheory.Hk3
variable {D : D7}
set_option maxHeartbeats 4000000
namespace GlobalTheory.DownEigen
theorem _root_.solution : GlobalTheory.Hk3.HoweUnram → ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.LiftRows.Given R F → R.FullP → ∀ i t, DownEig R i t := by
  intro hH D G _ _ Pl0 T A Ks _ _ _ R F hG hFP i t h hh s
  have hC := hG.core
  have hVinj : Function.Injective (R.HV i t).e := (hC.models.HV i t).1
  have hV : (Vc D i).rank = D.R.r + D.R.t := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  have hWr : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have unr : ∀ P, Good R t P → UnrPl P (Formalism.IndefR.Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).1 ∧
      UnrPl P (Formalism.IndefR.Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).2 := fun P hP =>
    GlobalTheory.FixAllGood.unrPl_chrTh ((GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t P hP).2 ((i : ℕ) + 1) (by omega) i.2)
      (GlobalTheory.T.splittingCharacters_unramified_offLevels R F hC.lev t P hP).1

  have eigV : ∀ P, Good R t P → ∀ cV y, IsEigV R i t h s y →
      (R.HV i t).e (evC (Vc D i) P (s P) cV • y) = hkF (Vc D i) P cV ((R.HV i t).e y) := by
    intro P hP cV y hy
    rw [map_smul, hkF_evC (Vc D i) P (s P) ((R.HV i t).e y) (fun d hd => by
      rw [← hh P hP, hy P d hP hd, map_smul]) cV]

  have matched : ∀ P, Good R t P → VacFix R.ψ (R.ωP i t) P → ∀ cV cW, Match R.ψ (R.ωP i t) P (dualC cV) cW →
      ∀ y, IsEigV R i t h s y → postOn (R.MW i (sg0 D A)) (hk (Wc D i) P cW) (R.thF i t y) =
        evC (Vc D i) P (s P) cV • R.thF i t y := by
    intro P hP hfx cV cW hM y hy
    rw [← thF_match' hC i t hP hfx hM (eigV P hP cV y hy), map_smul]

  have inert : ∀ P, Good R t P → Formalism.DivisionValues.conjPl P = P → ∀ d, ∃ l : ℂ, ∀ y, IsEigV R i t h s y →
      postOn (R.MW i (sg0 D A)) (hk (Wc D i) P (Finsupp.single d 1)) (R.thF i t y) = l • R.thF i t y := by
    intro P hP hc d
    have hr : Odd D.R.r := GlobalTheory.VacFixInert.r_odd
    have ht : Odd D.R.t := D.R.t_odd
    have hfx : VacFix R.ψ (R.ωP i t) P :=
      GlobalTheory.VacFixInert.vacFix_of_inert R.ψ (R.ωP i t) P (hFP i t).inert
        (by rw [hV, hWr]; have := ht.pos; omega) (by left; rw [hV]; exact hr.add_odd ht) hc (unr P hP).1 (unr P hP).2
    have hcorr := GlobalTheory.Hk3.CorrInert.sphCorr_of_inert hH R.ψ _ _ _ _ _ P (hC.thP.ωP i t) hc hfx
    obtain ⟨cS, hM⟩ := hcorr.2.1 (Finsupp.single d 1)
    have hM' : Match R.ψ (R.ωP i t) P (dualC (dualC cS)) (Finsupp.single d 1) := by rwa [dualC_dualC']
    exact ⟨_, matched P hP hfx (dualC cS) _ hM'⟩

  have split : ∀ P, Good R t P → Formalism.DivisionValues.conjPl P ≠ P → ∀ k, k ≤ (Wc D i).rank → ∃ l : ℂ, ∀ y, IsEigV R i t h s y →
      postOn (R.MW i (sg0 D A)) (hk (Wc D i) P (Finsupp.single (splitLab (Wc D i).rank k) 1)) (R.thF i t y) =
        l • R.thF i t y := by
    intro P hP hc
    obtain ⟨e, ϖ, x, he, h1, h2, hx⟩ := exists_split_data hc
    have hrk : (Vc D i).rank = (Wc D i).rank + D.R.t := by rw [hV, hWr]
    have hms0 := GlobalTheory.Hk3.SplitMatch.match_split R.ψ (Vc D i) (Wc D i) _ _ (R.ωP i t) P (hC.thP.ωP i t) hc
      (unr P hP).1 (unr P hP).2
    have hms := (hms0.2 e ϖ x D.R.t he h1 h2 hx).2 hrk
    obtain ⟨β, hβ⟩ := tri_solve' (X := MMap (R.MW i (sg0 D A))) (Wc D i).rank
      (fun k j => (Ideal.absNorm P.asIdeal : ℂ) ^ (((Wc D i).rank - j) * (k - j)) *
        (Formalism.L2.Col.gaussBin (Ideal.absNorm P.asIdeal) D.R.t (k - j) : ℂ) *
        (((Formalism.IndefR.Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).2 x : ℂ) *
          (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ (Wc D i).rank)⁻¹ ^ k *
        (((Formalism.IndefR.Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).1 x : ℂ) *
          (Real.sqrt (Ideal.absNorm P.asIdeal) : ℂ) ^ (Vc D i).rank) ^ j)
      (fun k => evC (Vc D i) P (s P) (Finsupp.single (splitLab (Vc D i).rank k) 1))
      (fun k => diag_ne_zero P _ _ x (Vc D i).rank (Wc D i).rank D.R.t k)
    intro k hkr
    refine ⟨β k, fun y hy => hβ (R.thF i t y)
      (fun j => postOn (R.MW i (sg0 D A)) (hk (Wc D i) P (Finsupp.single (splitLab (Wc D i).rank j) 1)) (R.thF i t y))
      (fun k' hk' => ?_) k hkr⟩
    have := matched P hP hms0.1 _ _ (hms k' (by omega)) y hy
    exact this.symm.trans (postOn_hk_splitC _ P _ _ _)

  let Sset : MMap (R.MW i (sg0 D A)) → Prop := fun u => ∃ y, IsEigV R i t h s y ∧ u = R.thF i t y
  obtain ⟨n, hβ⟩ := hC.lev.βW i
  have hlev := fun (P : Pl D.host.E) (hP : Good R t P) =>
    GlobalTheory.LevOp.level_operators (Wc D i) (R.βW i) (R.ΛW i) (1 ^ n) (R.datWp i R.triv) hβ P
      (by rw [one_pow, Nat.cast_one]; exact (Ideal.ne_top_iff_one _).1 P.isPrime.ne_top)
      (by
        intro PP hPP
        refine hP PP (hPP.imp id ?_)
        intro h
        exact absurd h (Finset.notMem_empty _))
  have hfix : ∀ P, Good R t P → ∀ u, Sset u → ∀ k ∈ hyp (Wc D i) P,
      GlobalTheory.Hk3.LabDet.rRep (R.MW i (sg0 D A)) k u = u := by
    rintro P hP u ⟨y, -, rfl⟩ k hk
    exact GlobalTheory.Hk3.LabDet.mult_lev _ _ _ _ _ (hC.thP.thF_mem i t y) k ((hlev P hP).1 k hk).1 ((hlev P hP).1 k hk).2
  have toOp : ∀ P d, (∃ l : ℂ, ∀ y, IsEigV R i t h s y →
      postOn (R.MW i (sg0 D A)) (hk (Wc D i) P (Finsupp.single d 1)) (R.thF i t y) = l • R.thF i t y) →
      ∃ l : ℂ, ∀ u, Sset u → opOf (GlobalTheory.Hk3.LabDet.rRep (R.MW i (sg0 D A))) P (Finsupp.single d 1) u = l • u := by
    rintro P d ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rintro u ⟨y, hy, rfl⟩
    exact (GlobalTheory.ConjScalar.OnePart.postOn_hk_single _ P d _).symm.trans (hl y hy)
  have key : ∀ P, Good R t P → ∀ d, ∃ l : ℂ, ∀ u, Sset u →
      opOf (GlobalTheory.Hk3.LabDet.rRep (R.MW i (sg0 D A))) P (Finsupp.single d 1) u = l • u := by
    intro P hP d
    by_cases hc : Formalism.DivisionValues.conjPl P = P
    · exact toOp P d (inert P hP hc d)
    · have hcc : Formalism.DivisionValues.conjPl (Formalism.DivisionValues.conjPl P) = P := Formalism.DivisionValues.ValuationRepresentative.conjPl_conjPl P
      have hP' := GlobalTheory.ConjScalar.OnePart.good_conj R t P hP
      exact scalar_of_split' _ P hc Sset (hfix P hP)
        (fun k hk => toOp P _ (split P hP hc k hk))
        (fun k hk => toOp _ _ (split _ hP' (by rw [hcc]; exact fun e => hc e.symm) k hk)) d
  have key2 : ∀ P d, ∃ l : ℂ, ∀ u, Sset u → ∀ B, Hecke₂ (Wc D i) (levS _ (R.βW i) (R.datWp i R.triv))
      (levChi _ (R.βW i) (R.datWp i R.triv)) (GlobalTheory.IndefiniteRowSideFullHecke.LabelSettingScalars.badPl R t) P d B →
        heckeOn (R.MW i (sg0 D A)) B u = l • u := by
    intro P d
    by_cases hP : Good R t P
    · obtain ⟨l, hl⟩ := key P hP d
      refine ⟨l, fun u hu B hB => ?_⟩
      have hs := (((hlev P hP).2.1 _ d B).1 hB).2
      have e1 : heckeOn (R.MW i (sg0 D A)) B u = ∑ γ ∈ B, GlobalTheory.Hk3.LabDet.rRep (R.MW i (sg0 D A)) γ u := by
        rw [← GlobalTheory.Hk3.LabDet.sum_rRep, LinearMap.sum_apply]
      exact e1.trans ((((GlobalTheory.T.spherical_label_operators_on_hyperspecial_fixed_vectors (Wc D i) P).1 d B hs).2 _ _ u (hfix P hP u hu)).trans (hl u hu))
    · refine ⟨0, fun u _ B hB => ?_⟩
      obtain ⟨_, _, _, _, ho, _⟩ := hB
      exact absurd ((GlobalTheory.LiftOntoCompare.offS_iff_good (R := R) t P).1 ho) hP
  choose ev hev using key2
  refine ⟨ev, fun y hy => ?_⟩
  exact (GlobalTheory.Hk3.LabDet.mem_partFull _ _ _ _ _ _ _).2 ⟨hC.thP.thF_mem i t y, fun P d B hB => hev P d _ ⟨y, hy, rfl⟩ B hB⟩
end GlobalTheory.DownEigen
