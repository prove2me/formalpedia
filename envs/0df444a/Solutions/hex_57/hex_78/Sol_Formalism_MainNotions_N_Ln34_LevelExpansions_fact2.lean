-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.LevelExpansions.fact2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:12:47.467737+00:00
-- url     : https://prove2.me/submissions/2e4341ad-cb07-4b32-9507-40bb8722fe8f

import Definitions.hex_1a.hex_25.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_PolyExpand
import Definitions.hex_76.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DescentValuation
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_d0.hex_d7.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ConstantCoeffQZeroEqP
import Definitions.hex_7e.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ExpansionLowCoeffsIntegral
import Theorems.hex_57.hex_c9.Thm_P2M_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_01_9a53430dc151
import Theorems.hex_5e.hex_0b.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_lev_Eat
import Theorems.hex_29.hex_79.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_aeval_lin
import Theorems.hex_5a.hex_a8.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_z_dvd
import Theorems.hex_fb.hex_dd.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_expansion_low_coeffs_integral
import Theorems.hex_ef.hex_bd.Thm_P2M_Formalism_MainNotions_N_Ln34_LevelExpansions_cc____ad4fc3faa019
import Theorems.hex_dc.hex_a4.Thm_Formalism_MainNotions_N_Ln34_LevelExpansions_is_root
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fa.hex_1a.Thm_Formalism_MainNotions_N_Ln34_CrystallineExponents_constantCoeff_q_zero_eq_p
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_ab.hex_b1.Thm_ReciprocityTheory_Coh_Cx_Hom_H_cls
import Theorems.hex_2d.hex_67.Thm_ReciprocityTheory_Coh_Cx_Hom_Z_apply
import Theorems.hex_3d.hex_fa.Thm_ReciprocityTheory_Coh_Cx_Hom_comp_f
import Theorems.hex_48.hex_80.Thm_ReciprocityTheory_Coh_Cx_Hom_id_H
import Theorems.hex_04.hex_b3.Thm_ReciprocityTheory_Coh_Cx_Hom_id_f
import Theorems.hex_01.hex_47.Thm_ReciprocityTheory_Coh_Cx_cls_add
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_Coh_Cx_cls_d
import Theorems.hex_e0.hex_0a.Thm_ReciprocityTheory_Coh_Cx_cls_eq_zero_iff
import Theorems.hex_a3.hex_f8.Thm_ReciprocityTheory_Coh_Cx_cls_neg
import Theorems.hex_e5.hex_0b.Thm_ReciprocityTheory_Coh_Cx_cls_smul
import Theorems.hex_5c.hex_d8.Thm_ReciprocityTheory_Coh_Cx_cls_sub
import Theorems.hex_72.hex_c2.Thm_ReciprocityTheory_Coh_Cx_cls_zero
import Theorems.hex_dc.hex_81.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_Tmap_mk
import Theorems.hex_e9.hex_b3.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_dHom_apply
import Theorems.hex_b1.hex_29.Thm_ReciprocityTheory_DiscreteGroups_LocalClassField_Herbrand_kerMap_coe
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.H_cls
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.Z_apply
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.comp_f
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_H
attribute [local simp] ReciprocityTheory.Coh.Cx.Hom.id_f
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_add
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_d
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_eq_zero_iff
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_neg
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_smul
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_sub
attribute [local simp] ReciprocityTheory.Coh.Cx.cls_zero
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.Tmap_mk
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.dHom_apply
attribute [local simp] ReciprocityTheory.DiscreteGroups.LocalClassField.Herbrand.kerMap_coe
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
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.LevelExpansions
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.DescentValuation PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable [IsDomain O] (hinj : Function.Injective (algebraMap O LL))
  [IsAdicComplete (Ideal.span {((PD.p : ℕ) : O)}) O] {s' : ℕ} {π' : LetA O n}
  {E : ZMod n → Polynomial O} (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations W 2 s' π' E) (hs : 2 * s' = PD.p - 1)
  (hs1 : 1 ≤ s') (c : ZMod n)
include hinj hp9 hs hs1
namespace Formalism.MainNotions.N.Ln34.LevelExpansions
theorem _root_.solution {ζU ζD : LL} (hU : IsPrimitiveRoot ζU PD.p) (hD : IsPrimitiveRoot ζD PD.p) {z : O}
    (hz : algebraMap O LL z = ζU) {rU rD : O}
    (hrU : constantCoeff (W.lev c ζU π') = algebraMap O LL rU) (hpU : (PD.p : O) ∣ rU ^ 2)
    (hrD : constantCoeff (W.lev c ζD π') = algebraMap O LL rD) (hpD : (PD.p : O) ∣ rD ^ 2)
    (hne : rU ≠ rD) (hp0 : (PD.p : O) ≠ 0) :
    ∃ a₂ : O, IsUnit a₂ ∧ (∀ ζ, W.lev c ζ (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') =
      C (algebraMap O LL a₂) * yR W π' c rU ζ * yR W π' c rD ζ) ∧ (rD - rU) ^ 2 ∣ (PD.p : O) := by
  have hπ0 := cc_π' W hp9 hs1 c
  obtain ⟨E₁, hE₁⟩ := Polynomial.dvd_iff_isRoot.2 (is_root W hinj hp9 c hU hrU)
  have hD1 : E₁.IsRoot rD := by
    have := is_root W hinj hp9 c hD hrD
    rw [hE₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.symm)
  obtain ⟨E₂, hE₂⟩ := Polynomial.dvd_iff_isRoot.2 hD1
  obtain ⟨-, -, ⟨w, hw⟩, hdeg, ⟨w', hw'⟩, -⟩ := hp9
  have hd := hdeg c
  have hE20 : E₂ ≠ 0 := by
    intro h; rw [hE₁, hE₂, h, mul_zero, mul_zero] at hd; simp at hd
  rw [hE₁, hE₂, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hE20),
    Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) hE20, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_X_sub_C] at hd
  obtain ⟨a₂, ha₂⟩ := Polynomial.natDegree_eq_zero.1 (show E₂.natDegree = 0 by omega)
  have hfac : ∀ ζ, W.lev c ζ (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') =
      C (algebraMap O LL a₂) * yR W π' c rU ζ * yR W π' c rD ζ := by
    intro ζ
    rw [lev_Eat, hE₁, hE₂, ← ha₂, map_mul, map_mul, aeval_lin, aeval_lin, Polynomial.aeval_C,
      PowerSeries.algebraMap_apply]
    ring
  refine ⟨a₂, ?_, hfac, ?_⟩
  · have h1 := congrArg constantCoeff (congrFun hw' c)
    have h2 : constantCoeff (Formalism.MainNotions.DeltaInvariantLattices.Eat E π' c) = rU * rD * a₂ := by
      show constantCoeff (Polynomial.aeval (π' c) (E c)) = _
      rw [hE₁, hE₂, ← ha₂]
      simp [hπ0, PowerSeries.algebraMap_apply]
      ring
    have h3 : constantCoeff (W.q c) = (PD.p : O) := Formalism.MainNotions.N.Ln34.CrystallineExponents.constantCoeff_q_zero_eq_p W
    rw [Pi.mul_apply, map_mul, h2, h3] at h1
    obtain ⟨tU, htU⟩ := hpU
    obtain ⟨tD, htD⟩ := hpD
    have h4 : (PD.p : O) ^ 2 * (a₂ * (a₂ * constantCoeff ((w' : LetA O n) c) ^ 2 * tU * tD)) =
        (PD.p : O) ^ 2 * 1 := by
      conv_rhs => rw [h1]
      rw [mul_pow, mul_pow, mul_pow, htU, htD]; ring
    exact IsUnit.of_mul_eq_one _ (mul_left_cancel₀ (pow_ne_zero 2 hp0) h4)
  · obtain ⟨h0, h1, hq1, -⟩ := levπ01 W c ζU hU
    obtain ⟨o₀, o₁, ho₀, ho₁⟩ := expansion_low_coeffs_integral W hinj c hU hz (w : LetA O n)
    obtain ⟨o₀', -, ho₀', -⟩ := expansion_low_coeffs_integral W hinj c hU hz (w' : LetA O n)
    have sectionFrameQuotient : constantCoeff (yR W π' c rU ζU) = 0 := by
      rw [yR, map_sub, hrU, constantCoeff_C, sub_self]
    have hyD0 : constantCoeff (yR W π' c rD ζU) = algebraMap O LL (rU - rD) := by
      rw [yR, map_sub, hrU, constantCoeff_C, map_sub]
    obtain ⟨s₀, rfl⟩ : ∃ s₀, s' = s₀ + 1 := ⟨s' - 1, by omega⟩
    have hyU1 : coeff 1 (yR W π' c rU ζU) =
        (ζU - 1) ^ s₀ * algebraMap O LL (o₁ * (z - 1) + o₀ * ((s₀ + 1 : ℕ) : O) * z) := by
      rw [yR, map_sub, coeff_C, if_neg one_ne_zero, sub_zero, hw, map_mul, map_pow, coeff_one_mul,
        coeff_one_pow, map_pow, h0, h1, ho₀, ho₁]
      simp only [map_add, map_mul, map_sub, hz, map_one, map_natCast, Nat.add_sub_cancel]
      ring
    rw [hw', map_mul, hfac] at hq1
    simp only [coeff_one_mul, map_mul, sectionFrameQuotient, hyD0, hyU1, ho₀', constantCoeff_C, coeff_C,
      if_neg one_ne_zero] at hq1
    have h5 : (PD.p : O) = (z - 1) ^ (s₀ + 1) * (rD - rU) *
        (-(o₀' * a₂ * (o₁ * (z - 1) + o₀ * ((s₀ + 1 : ℕ) : O) * z))) := by
      apply hinj
      rw [map_natCast, ← hq1]
      simp only [map_add, map_mul, map_sub, hz, map_one, map_natCast, map_pow, map_neg]
      ring
    obtain ⟨t, ht⟩ := z_dvd hinj hU hz
    rw [← hs] at ht
    set Ω := -(o₀' * a₂ * (o₁ * (z - 1) + o₀ * ((s₀ + 1 : ℕ) : O) * z))
    refine ⟨t * Ω ^ 2, mul_left_cancel₀ hp0 ?_⟩
    have : (PD.p : O) * (PD.p : O) = ((z - 1) ^ (s₀ + 1) * (rD - rU) * Ω) ^ 2 := by
      rw [← h5]; ring
    rw [this, mul_pow, mul_pow, ← pow_mul, mul_comm (s₀ + 1), ht]
    ring
end Formalism.MainNotions.N.Ln34.LevelExpansions
