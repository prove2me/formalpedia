-- Prove2me | solution 1 for GlobalTheory.DensityEuler.hasProd_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:04:11.813391+00:00
-- url     : https://prove2.me/submissions/ad1336fd-5936-4eef-8cf5-676aed1a13ff

import Mathlib
import Definitions.hex_a7.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualUnramifiedPlaces
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_29.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RootDiscrGeThreeHalvesOfIsTotallyComplex
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_69.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmEulerProductDiscrUnramified
import Theorems.hex_e5.hex_e7.Thm_GlobalTheory_DensityEuler_conjIdeal_eq_comap
import Theorems.hex_65.hex_3d.Thm_GlobalTheory_DensityEuler_comap_mem_primesOver
import Theorems.hex_b3.hex_39.Thm_GlobalTheory_DensityEuler_comap_ne_of_inertiaDeg_eq_one
import Theorems.hex_a4.hex_68.Thm_GlobalTheory_DensityEuler_sum_eq_two
import Theorems.hex_f7.hex_47.Thm_GlobalTheory_DensityEuler_unramifiedPlace
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e6.hex_5c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualUnramifiedPlaces_density_factor_pos
import Theorems.hex_5d.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualUnramifiedPlaces_one_lt_resCard
import Theorems.hex_f6.hex_09.Thm_GlobalTheory_InertField_isField_of_inert
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ad.hex_81.Thm_GlobalTheory_SplitPlace_not_isField_of_split
import Theorems.hex_44.hex_f3.Thm_GlobalTheory_quadratic_unramified_iff_inert_or_split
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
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
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.DensityEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace GlobalTheory.DensityEuler
theorem _root_.solution (hc : Formalism.BasicNotions.CMData F E) (M : ℕ) (hM : 1 ≤ M)
    (v : HeightOneSpectrum (𝓞 F)) :
    HasProd (fun P : v.asIdeal.primesOver (𝓞 E) => Formalism.HermitianLatticesTheory.eulerFac E M P.1)
      (1 - GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.eta F E v ^ M * (GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard F v ^ M)⁻¹)⁻¹ := by
  classical
  have := v.isMaximal
  have hpos := GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.density_factor_pos F E v M hM
  have hsum := sum_eq_two hc.deg2 v
  have hq := GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.one_lt_resCard F v
  suffices h : ∏ P : v.asIdeal.primesOver (𝓞 E), Formalism.HermitianLatticesTheory.eulerFac E M P.1 =
      (1 - GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.eta F E v ^ M * (GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard F v ^ M)⁻¹)⁻¹ from
    h ▸ hasProd_fintype _
  rcases (GlobalTheory.quadratic_unramified_iff_inert_or_split F E hc.deg2 v).1 (unramifiedPlace hc v)
    with h | h
  · have heta : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.eta F E v = -1 :=
      if_pos (GlobalTheory.InertField.isField_of_inert F E hc.deg2 v h)
    have hm := h.isMaximal (Ideal.map_ne_bot_of_ne_bot v.ne_bot)
    have heq : ∀ Q : v.asIdeal.primesOver (𝓞 E),
        v.asIdeal.map (algebraMap (𝓞 F) (𝓞 E)) = Q.1 := fun Q =>
      hm.eq_of_le Q.2.1.ne_top (Ideal.map_le_iff_le_comap.2 Q.2.2.over.le)
    have : Subsingleton (v.asIdeal.primesOver (𝓞 E)) :=
      ⟨fun a b => Subtype.ext ((heq a).symm.trans (heq b))⟩
    obtain ⟨P⟩ := v.asIdeal.nonempty_primesOver (S := 𝓞 E)
    have hfix : Formalism.HermitianLatticesTheory.conjIdeal (K := E) P.1 = P.1 := by
      rw [conjIdeal_eq_comap hc]
      exact congrArg Subtype.val (Subsingleton.elim (⟨_, comap_mem_primesOver hc _ P.2⟩ :
        v.asIdeal.primesOver (𝓞 E)) P)
    have hN : (Ideal.absNorm P.1 : ℝ) = GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard F v ^ 2 := by
      rw [← heq P, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E, hc.deg2,
        Nat.cast_pow]
      rfl
    rw [Fintype.prod_subsingleton _ P, Formalism.HermitianLatticesTheory.eulerFac, if_pos hfix, hN,
      Real.sqrt_sq (by linarith), heta, zpow_neg, zpow_natCast]
  · have heta : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.eta F E v = 1 :=
      if_neg (GlobalTheory.SplitPlace.not_isField_of_split F E hc.deg2 v h)
    have hcard : Fintype.card (v.asIdeal.primesOver (𝓞 E)) = 2 := by
      rw [← h, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hone : ∀ P : v.asIdeal.primesOver (𝓞 E),
        1 ≤ P.1.ramificationIdx (𝓞 F) * P.1.inertiaDeg (𝓞 F) := fun P =>
      Nat.mul_pos (Ideal.ramificationIdx_pos _ _) (Ideal.inertiaDeg_pos _ _)
    have h1 : ∑ _P : v.asIdeal.primesOver (𝓞 E), 1 =
        ∑ P : v.asIdeal.primesOver (𝓞 E),
          P.1.ramificationIdx (𝓞 F) * P.1.inertiaDeg (𝓞 F) := by
      rw [hsum]; simpa using hcard
    rw [heta, one_pow, one_mul] at hpos ⊢
    have hfac : ∀ P : v.asIdeal.primesOver (𝓞 E), Formalism.HermitianLatticesTheory.eulerFac E M P.1 =
        (1 - (GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard F v ^ M)⁻¹) ^ (-(1 : ℝ) / 2) := by
      intro P
      have hf : P.1.inertiaDeg (𝓞 F) = 1 := Nat.eq_one_of_mul_eq_one_left
        ((Finset.sum_eq_sum_iff_of_le (fun P _ => hone P)).1 h1 P (Finset.mem_univ _)).symm
      have hne : Formalism.HermitianLatticesTheory.conjIdeal (K := E) P.1 ≠ P.1 := by
        rw [conjIdeal_eq_comap hc]
        exact comap_ne_of_inertiaDeg_eq_one hc v P.2 hf
      have hN : (Ideal.absNorm P.1 : ℝ) = GlobalTheory.IndefiniteRowSideFullHecke.SelfDualUnramifiedPlaces.resCard F v := by
        have := P.2.1
        have := P.2.2
        rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1, hf, pow_one]
        rfl
      rw [Formalism.HermitianLatticesTheory.eulerFac, if_neg hne, hN, zpow_neg, zpow_natCast]
    rw [Finset.prod_congr rfl (fun P _ => hfac P), Finset.prod_const, Finset.card_univ, hcard,
      ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      show (-(1 : ℝ) / 2 * ((2 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
end GlobalTheory.DensityEuler
