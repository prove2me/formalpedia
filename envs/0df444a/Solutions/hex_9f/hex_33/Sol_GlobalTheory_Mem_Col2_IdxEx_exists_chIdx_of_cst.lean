-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.IdxEx.exists_chIdx_of_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:15:27.810263+00:00
-- url     : https://prove2.me/submissions/d1c749de-21a4-48fe-aa33-1dbc1b38d11f

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_52.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsNormalFormLattice
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeNormalFormCoordinates
import Definitions.hex_91.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeightedBoxSumAtPrimeEqOfBoundedSchwartz
import Definitions.hex_e6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingBoundedIntegral
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_38.hex_be.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ParahoricLeIntegralGl
import Definitions.hex_8b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsNormEqOfSplitFactor
import Definitions.hex_bb.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiMapsAndOmegaLaw
import Definitions.hex_0a.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleRepresentativesFiniteLevelCosetsStatement
import Definitions.hex_4d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormModuloUnipotentSemidirectStatement
import Definitions.hex_aa.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatticeNormalFormOfBetweenStatement
import Definitions.hex_51.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnLevelAtTwistPrimeStatement
import Definitions.hex_1e.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeMulOnSymmetricLevelAtTypePrimeStatement
import Definitions.hex_46.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowTypeOneAddPrimeSmulEqOneStatement
import Definitions.hex_85.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepDatumBoundedAtTypePrimeStatement
import Definitions.hex_ed.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineEigenvalueEqOneOfBoxSumNeZeroStatement
import Definitions.hex_a9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfoldingCharArgMulLeftUnipotentStatement
import Definitions.hex_d7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormOneDetEqOneStatement
import Definitions.hex_de.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelGroupModTypePrimeStatement
import Definitions.hex_53.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelGroupReductionStepZeroTypePrimeStatement
import Definitions.hex_db.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCharacterStepZeroTypePrimeStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelStepZeroAtTwistPrimeFullStatement
import Definitions.hex_15.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjConjLevelLeIntegralGLAtTypePrimeStatement
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeNormalFormViaMatrixStatement
import Definitions.hex_09.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotMemVGsOfMemQE
import Theorems.hex_b0.hex_2d.Thm_GlobalTheory_Mem_Col2_IdxEx_homBdd_mono
import Theorems.hex_70.hex_da.Thm_GlobalTheory_Mem_Col2_IdxEx_integrand_funBdd
import Theorems.hex_85.hex_e6.Thm_GlobalTheory_Mem_Col2_IdxEx_of_intHom_joinCol
import Theorems.hex_e3.hex_03.Thm_GlobalTheory_Mem_Col2_IdxEx_charTo
import Theorems.hex_f2.hex_30.Thm_P2M_GlobalTheory_Mem_Col2_IdxEx_omPhi_bdd__771bc5e745f9
import Theorems.hex_be.hex_70.Thm_GlobalTheory_Mem_Col2_IdxEx_chiMul
import Theorems.hex_6e.hex_11.Thm_GlobalTheory_Mem_Col2_IdxEx_chiTriv_last
import Theorems.hex_72.hex_e3.Thm_GlobalTheory_Mem_Col2_IdxEx_chiTriv_mid
import Theorems.hex_bb.hex_43.Thm_GlobalTheory_Mem_Col2_IdxEx_exists_levQ
import Theorems.hex_ee.hex_b9.Thm_GlobalTheory_Mem_Col2_IdxEx_Rep_int
import Theorems.hex_b7.hex_29.Thm_GlobalTheory_Mem_Col2_IdxEx_exists_sets
import Theorems.hex_6d.hex_c2.Thm_GlobalTheory_Mem_Col2_IdxEx_psiAt_add
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a8.hex_01.Thm_Formalism_PairingDivisionLocalBalance_GeV_int
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_68.hex_0d.Thm_GlobalTheory_DatumLaw_IsMul_int
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_49.hex_6c.Thm_GlobalTheory_LastSteps_cOf_pen
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_LastSteps_cOf_top
import Theorems.hex_12.hex_3b.Thm_GlobalTheory_LastSteps_good_omPhi
import Theorems.hex_59.hex_36.Thm_GlobalTheory_LastSteps_joinCol_add
import Theorems.hex_33.hex_85.Thm_GlobalTheory_LastSteps_joinCol_mem
import Theorems.hex_2f.hex_c5.Thm_GlobalTheory_Mem_Col2_IdxEx_isAdmissibleIntegralBasisChange_one
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_Proof_NormalFormAtPrime_qOf_ne_zero
import Theorems.hex_24.hex_a9.Thm_GlobalTheory_Proof_unfolding_bounded_integral_unfold_bdd
import Theorems.hex_be.hex_3d.Thm_GlobalTheory_QNormal_IntHom_pow_mono
import Theorems.hex_76.hex_74.Thm_GlobalTheory_QNormal_IntV_zero
import Theorems.hex_11.hex_3f.Thm_GlobalTheory_QNormal_between_iff
import Theorems.hex_2d.hex_df.Thm_GlobalTheory_QNormal_intHom_iff
import Theorems.hex_48.hex_6c.Thm_GlobalTheory_QNormal_mem_stdAt_iff
import Theorems.hex_b9.hex_48.Thm_GlobalTheory_T_exists_levelGroup_mod_typePrime
import Theorems.hex_ae.hex_6c.Thm_GlobalTheory_T_levelCharacter_stepZero_typePrime
import Theorems.hex_e8.hex_a2.Thm_GlobalTheory_T_levelGroupReduction_stepZero_typePrime
import Theorems.hex_c9.hex_00.Thm_GlobalTheory_T_level_stepZero_at_twistPrime_full
import Theorems.hex_4a.hex_30.Thm_GlobalTheory_T_rowType_one_add_prime_smul_eq_one
import Theorems.hex_ac.hex_db.Thm_GlobalTheory_T_unfolding_bounded_integral
import Theorems.hex_f3.hex_ae.Thm_GlobalTheory_TopStep_qOf_ne_zero
import Theorems.hex_ac.hex_54.Thm_GlobalTheory_boxSum_eq_of_funBdd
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal
open GlobalTheory.IndefiniteRowSideFullHecke.SourceLatticeInvariance (DegOneUnram)
open GlobalTheory.IndefiniteRowSideFullHecke.SandwichNormalForm (NF)
open GlobalTheory.Proof.NormalFormAtPrime
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable {Ch : Chars X Pr R.m} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {cst : LocCst X (rowSG Pr sel mu)}
open Classical
namespace GlobalTheory.Mem.Col2.IdxEx
theorem _root_.solution {G : ChGlob X R.m} (hd : ∀ P : rowSG Pr sel mu, DegOneUnram P.1)
    (hdis : ∀ P ∈ QE sel (mu : Chr X.F X.E X.K), P ∉ Pr.vGs) (hc : cst.Ok) (hs : cst.sharp = true) (hM : R.m ≤ cst.M)
    (hxi : XiUnitAt (rowSG Pr sel mu) G.xi0) (hW : cst.WeilTied G.σ₀ G.xi0)
    (hmuQ : ∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
      cst.muq (i + 1) P = (((Ch.muVal ⟨i, h⟩ P.1)⁻¹ * (qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ) : X.K))
    (hmuG : ∀ (i : ℕ) (h : i < R.m) (P : rowSG Pr sel mu), P.1 ∈ Pr.vGs → ∀ qu : X.Eˣ, (qu : X.E) = (qOf P.1 : X.E) →
      G.σ₀ (cst.muq (i + 1) P) =
        (((G.mu0 ⟨i, h⟩).locK P.1 qu : ℂˣ) : ℂ)⁻¹ * G.σ₀ ((((qValC (mu : Chr X.F X.E X.K) P.1)⁻¹ : X.Kˣ)) : X.K))
    (hmu0 : ∀ (j : Fin R.m) (w : {w // w ∈ Pr.vGs}) (x : X.Eˣ) (y : 𝓞 X.E) (c : (𝓞 X.E ⧸ w.1.asIdeal)ˣ), (x : X.E) = (y : X.E) →
      (c : 𝓞 X.E ⧸ w.1.asIdeal) = Ideal.Quotient.mk w.1.asIdeal y →
      (((G.mu0 j).locK w.1 x : ℂˣ) : ℂ) = G.σ₀ (((Ch.chi j w c)⁻¹ : X.Kˣ) : X.K))
    (hpsi : ∀ (P : rowSG Pr sel mu) (a : X.E), P.1 ∈ Pr.vGs → IntAt P.1 a →
      cst.psi P (a / (qOf P.1 : X.E)) = psi0P Ch P.1 (redP P.1 a))
    (hDG : ∀ P : rowSG Pr sel mu, P.1 ∈ Pr.vGs → cst.D P = 1)
    (hDQ : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P)
    (hD : ∀ P : rowSG Pr sel mu, P.1 ∉ Pr.vGs → 2 * (R.m - 1) + 1 ≤ cst.D P) :
    ∃ L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)), L.Ok Ch sel mu cst G (R.m - 2) ∧
      ∀ j (b : L.β j) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs → NF Pr j P.1 (L.h j b P) := by
  obtain ⟨m2, hm2⟩ : ∃ m2, R.m = m2 + 2 := ⟨R.m - 2, by have := R.two_le_m; omega⟩
  rw [show R.m - 2 = m2 by omega]
  have hA : R.m ≤ cst.A := hM.trans hc.M_le_A
  have hB : R.m ≤ cst.B := hM.trans hc.M_le_B
  choose F hR h0 hlast hbig hmid using fun P : rowSG Pr sel mu =>
    exists_sets (Ch := Ch) hc (hd P) (hD P) hm2 fun i hi hP => by
      rw [hmuQ i hi P hP]
      exact Units.ne_zero _
  have hle : ∀ P j, ∀ h ∈ F P j, j ≤ m2 + 1 := fun P j h hh => by
    by_contra e
    rw [hbig P j (by omega)] at hh
    exact hh
  have hmul : ∀ P j, ∀ h ∈ F P j, ChiMul Ch sel mu cst j P h := fun P j h hh =>
    chiMul hc hs (hD P) (by have := hle P j h hh; omega) ((hR P j).2 h hh).1
  have htriv : ∀ P i, ∀ h ∈ F P (i + 1), ChiTriv Ch sel mu cst (i + 1) P h := fun P i h hh => by
    rcases (Nat.le_of_succ_le_succ (hle P _ h hh)).lt_or_eq with e | e
    · obtain ⟨a, ha, hE⟩ := (hmid P i e).1 h hh
      exact chiTriv_mid hc hs (hd P) (hD P) (by omega) ((hR P i).2 a ha).1 ((hR P _).2 h hh).1 hE
    · exact chiTriv_last (by unfold cOf; omega) (hmul P _ h hh)
  have hlG : ∀ j (w : {w // w ∈ Pr.vGs}), ∀ h ∈ F ⟨w.1, Finset.mem_union_left _ w.2⟩ j,
      ∃ lev : Lev (𝓞 X.E ⧸ w.1.asIdeal) X.K (R.N j), GrpG sel mu cst j ⟨w.1, Finset.mem_union_left _ w.2⟩ h lev ∧
        ChrG Ch sel mu cst j ⟨w.1, Finset.mem_union_left _ w.2⟩ h lev ∧ (j = 0 → lev = colLev Ch j w) := by
    intro j w h hh
    cases j with
    | zero =>
      rw [h0] at hh
      obtain rfl : h = 1 := hh
      exact ⟨_, GlobalTheory.T.levelGroupReduction_stepZero_typePrime Ch sel mu cst ⟨w.1, Finset.mem_union_left _ w.2⟩ w.2 hs (hd _),
        GlobalTheory.T.levelCharacter_stepZero_typePrime Ch sel mu cst ⟨w.1, Finset.mem_union_left _ w.2⟩ w.2 hs fun a => hpsi _ a w.2, fun _ => rfl⟩
    | succ i =>
      have hr := (hR _ _).2 h hh
      obtain ⟨lev, a, b⟩ := GlobalTheory.T.exists_levelGroup_mod_typePrime Ch sel mu cst _ ⟨w.1, Finset.mem_union_left _ w.2⟩ h hc w.2 (hd _) (hr.1.1 w.2)
        (hr.int _) (GlobalTheory.T.rowType_one_add_prime_smul_eq_one Ch mu _ _ _ (by have := hle _ _ h hh; omega)) (hmul _ _ h hh) (htriv _ _ h hh)
      exact ⟨lev, a, b, fun e => by omega⟩
  have hlQ : ∀ j (w : {w // w ∈ QE sel (mu : Chr X.F X.E X.K)}), ∀ h ∈ F ⟨w.1, Finset.mem_union_right _ w.2⟩ j,
      ∃ lev : LevI X.E X.K (R.N j) w.1, GrpQ sel mu cst j ⟨w.1, Finset.mem_union_right _ w.2⟩ h lev ∧
        ChrQ Ch sel mu cst j ⟨w.1, Finset.mem_union_right _ w.2⟩ h lev ∧ (j = 0 → lev = ⟨⊤, 1⟩) := by
    intro j w h hh
    cases j with
    | zero =>
      rw [h0] at hh
      obtain rfl : h = 1 := hh
      obtain ⟨a, b⟩ := GlobalTheory.T.level_stepZero_at_twistPrime_full Ch sel mu cst ⟨w.1, Finset.mem_union_right _ w.2⟩ (hdis _ w.2) hc
      exact ⟨_, a, b, fun _ => rfl⟩
    | succ i =>
      obtain ⟨lev, a, b⟩ := exists_levQ (hmul _ _ h hh) (htriv _ _ h hh)
      exact ⟨lev, a, b, fun e => by omega⟩
  choose lG lG1 lG2 lG3 using hlG
  choose lQ lQ1 lQ2 lQ3 using hlQ
  have hfin : ∀ j, Finite (∀ P : rowSG Pr sel mu, F P j) := fun j => by
    have := fun P => (hR P j).1.to_subtype
    infer_instance
  let L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K)) :=
    { β := fun j => ∀ P : rowSG Pr sel mu, F P j
      finβ := fun j => @Fintype.ofFinite _ (hfin j)
      decβ := fun _ => Classical.decEq _
      h := fun _ b P => (b P).1
      levG := fun j b w => lG j w _ (b _).2
      levQ := fun j b w => lQ j w _ (b _).2 }
  have rep : ∀ j (b : L.β j) (P : rowSG Pr sel mu), Rep Pr j P.1 (L.h j b P) := fun j b P => (hR P j).2 _ (b P).2
  have one : ∀ j, (∀ P, F P j = {1}) → (∃ b : L.β j, ∀ b', b' = b) ∧ ∀ b P, L.h j b P = 1 := fun j hj => by
    have h1 : ∀ (b : L.β j) P, L.h j b P = 1 := fun b P => by
      have := (b P).2
      exact (Set.ext_iff.1 (hj P) _).1 this
    exact ⟨⟨fun P => ⟨1, by rw [hj]; rfl⟩, fun b' => funext fun P => Subtype.ext (h1 b' P)⟩, h1⟩
  have bdd := fun i (hi : i + 2 ≤ R.m) (al : L.β i) (P : rowSG Pr sel mu) (h : AutY X R (i + 1)) (hh : admitted Pr (i + 1) P.1 h) =>
    omPhi_bdd' (Ch := Ch) hc (hD P) hi (rep i al P).1 hh
  have bl := fun (al : L.β m2) (P : rowSG Pr sel mu) => (bdd m2 (by omega) al P 1 (isAdmissibleIntegralBasisChange_one _ _)).1
  have c1 : 1 ≤ cOf R m2 := by unfold cOf; omega
  refine ⟨L, ?_, fun j b P => (rep j b P).2⟩
  exact
    { hm := hm2
      cst_ok := hc
      xiUnitAtPrime := hxi
      weil := hW
      muqQ := hmuQ
      muqG := hmuG
      mu0G := hmu0
      psi0 := hpsi
      deep := fun A B h1 h2 i hi al be P => by
        funext xj
        obtain ⟨b1, b2⟩ := bdd i (by omega) al P _ (rep _ be P).1
        have I := integrand_funBdd (charTo hc P) b1 b2 xj
        exact (GlobalTheory.boxSum_eq_of_funBdd X.E X.K P.1 (hd P).1 _ _ _ I A B (hA.trans h1) (hB.trans h2)).trans
          (GlobalTheory.boxSum_eq_of_funBdd X.E X.K P.1 (hd P).1 _ _ _ I cst.A cst.B hA hB).symm
      zero_uniq := (one 0 h0).1
      zero_h := (one 0 h0).2
      zero_G := fun b => funext fun w => lG3 0 w _ (b _).2 rfl
      zero_Q := fun b => funext fun w => lQ3 0 w _ (b _).2 rfl
      last_uniq := (one _ hlast).1
      last_h := (one _ hlast).2
      nonvan := fun i hi b P => by
        choose a ha hE using fun P => (hmid P i hi).1 _ (b P).2
        exact ⟨fun P => ⟨a P, ha P⟩, hE P⟩
      inj := fun i hi b b' hb => funext fun P => Subtype.ext ((hmid P i hi).2.1 _ (b P).2 _ (b' P).2 (hb P))
      surj := fun i hi hh h1 h2 h3 => by
        choose a ha hE using fun P => (hmid P i hi).2.2 (hh P) ⟨h1 P, fun hP => (between_iff hP _).1 (h2 P hP)⟩ (by
          obtain ⟨al, hal⟩ := h3 P
          exact ⟨_, (al P).2, hal⟩)
        exact ⟨fun P => ⟨a P, ha P⟩, hE⟩
      stabG := fun j b P => (rep j b P).1.1
      depthG := hDG
      depthQ := hDQ
      depthQ' := hD
      boundQ := fun j b P hP => (between_iff hP _).2 ((rep j b P).1.2 hP)
      psiSupp := fun al P x₀ y' hx => by
        by_cases hP : P.1 ∈ Pr.vGs
        · rw [if_pos hP, pow_one]
          exact (mem_stdAt_iff _).1 ((LastSteps.joinCol_mem (LastSteps.cOf_pen hm2) (LastSteps.cOf_top hm2) _ _).1
            ((LastSteps.good_omPhi Ch sel mu cst hm2 P hP ((rep _ al P).1.1 hP)).1 _ hx)).2
        · rw [if_neg hP]
          exact (of_intHom_joinCol c1 ((homBdd_mono hM (bl al P)).1 _ hx)).2
      psiInv := fun al P x₀ y' z hz => by
        by_cases hP : P.1 ∈ Pr.vGs
        · have hq := qOf_ne_zero P.1
          simp only [if_pos hP, pow_zero, inv_one, one_mul] at hz
          have := (LastSteps.good_omPhi Ch sel mu cst hm2 P hP ((rep _ al P).1.1 hP)).2.1 (joinCol x₀ y')
            (joinCol 0 ((qOf P.1 : X.E)⁻¹ • z)) ((LastSteps.joinCol_mem (LastSteps.cOf_pen hm2) (LastSteps.cOf_top hm2) _ _).2
              ⟨fun _ _ => zero_mem _, by rw [smul_inv_smul₀ hq]; exact (mem_stdAt_iff _).2 hz⟩)
          rw [← LastSteps.joinCol_add, smul_zero, add_zero, smul_inv_smul₀ hq] at this
          exact this
        · rw [if_neg hP] at hz
          have := psiAt_add hM (bl al P) x₀ 0 y' z (fun _ _ => by simpa using IntV.zero P.1) hz
          rwa [add_zero] at this
      xiSupp := fun i hi al be P x hx =>
        (intHom_iff _).1 (((GlobalTheory.Proof.unfolding_bounded_integral.unfold_bdd X.E X.K P.1 _ _ _ _ (cst.psi P) _ cst.A cst.B _
          (bdd i (by omega) al P _ (rep _ be P).1).1).1 x (right_ne_zero_of_mul hx)).pow_mono hA)
      xiInv := fun i hi al be P x z hz => by
        have := (GlobalTheory.Proof.unfolding_bounded_integral.unfold_bdd X.E X.K P.1 _ _ _ _ (cst.psi P) _ cst.A cst.B _
          (homBdd_mono hB (bdd i (by omega) al P _ (rep _ be P).1).1)).2 x _
          ((intHom_iff (((qOf P.1 : X.E) ^ cst.B)⁻¹ • z)).2 hz)
        rw [smul_inv_smul₀ (pow_ne_zero _ (qOf_ne_zero P.1))] at this
        unfold XiAt
        exact congrArg _ this
      psiSuppX := fun al P x₀ y' hx => (intHom_iff _).1 (of_intHom_joinCol c1 ((homBdd_mono hA (bl al P)).1 _ hx)).1
      psiInvX := fun al P x₀ z y' hz => by
        have := psiAt_add hB (bl al P) x₀ z y' 0 ((intHom_iff _).2 hz) (by simpa using IntV.zero P.1)
        rwa [add_zero] at this
      int := fun j b P => (rep j b P).int _
      grpQ := fun j b P => lQ1 j P _ (b _).2
      chrQ := fun j b P => lQ2 j P _ (b _).2
      grpG := fun j b w => lG1 j w _ (b _).2
      chrG := fun j b w => lG2 j w _ (b _).2 }
end GlobalTheory.Mem.Col2.IdxEx
