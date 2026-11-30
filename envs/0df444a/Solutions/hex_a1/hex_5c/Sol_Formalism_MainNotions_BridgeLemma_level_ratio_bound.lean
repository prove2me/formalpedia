-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.level_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:33:49.300618+00:00
-- url     : https://prove2.me/submissions/19ef3300-f3b8-4526-8f22-f8545b564746

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_31.hex_8f.Def_Formalism_GL3MeanSquares_GlobalBoundRefinementResults
import Definitions.hex_76.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MassRatioFormula
import Definitions.hex_1d.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CorollaryAOfPropositionA
import Definitions.hex_52.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CriticalThresholdLowerBound
import Definitions.hex_ea.hex_05.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DegreeRatioFormulaStatement
import Theorems.hex_31.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_sza_card_Tau
import Theorems.hex_c7.hex_ff.Thm_Formalism_MainNotions_BridgeLemma_sza_tcrit_pos
import Theorems.hex_94.hex_9f.Thm_Formalism_MainNotions_BridgeLemma_sza_Tr_pos
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField IsDedekindDomain Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : D7) (C0 C1 : ℝ) (hD : StandingNumericalData D C0) (hC0 : 1 ≤ C0) (ha : LocalBesselAndTopKernel.projection_sandwich_lattice D) (hb : LocalBesselAndTopKernel.MassRatio₂ D C1) :
    LocalBesselAndTopKernel.kernel_index_full_lattice D (C1 * (C0 * Real.exp 1)) := by
  intro u u'
  have hk5 : 5 ≤ D.R.k := by
    have h1 := D.R.m_add_three_le_k
    have h2 := D.R.two_le_m
    omega
  have hf1 : 1 ≤ D.R.f := by
    have : 0 < D.R.n := by unfold Ranks.n; positivity
    unfold Ranks.f; omega
  obtain ⟨_, _, _, _, _, _, _, _, _, hwin, _⟩ := hD
  set x : ℝ := (D.R.f : ℝ) * (2 : ℝ) ^ ((3 : ℝ) - D.R.k) with hx
  set A : D.what₂.Word → ℝ := fun w => ∏ τ, (Tcrit D w τ / Tr D w) ^ D.R.k with hA
  set P : D.what₂.Word → ℝ := fun w => ∏ τ, Tcrit D w τ ^ D.R.k with hP
  have hApos : ∀ w, 0 < A w := fun w =>
    Finset.prod_pos fun τ _ => pow_pos (div_pos (sza_tcrit_pos D w τ) (sza_Tr_pos D w)) _
  have hPpos : ∀ w, 0 < P w := fun w => Finset.prod_pos fun τ _ => pow_pos (sza_tcrit_pos D w τ) _
  have hAP : ∀ w, Tr D w ^ (D.R.k * D.R.f) * A w = P w := by
    intro w
    simp only [hA, hP, div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, sza_card_Tau, ← pow_mul]
    field_simp [(pow_pos (sza_Tr_pos D w) (D.R.k * D.R.f)).ne']
  have hR : ∀ w, 0 < D.what₂.Dstar / (D.duS w : ℝ) := fun w =>
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hApos w)) (ha w).1
  have hd0 : ∀ w, (0 : ℝ) ≤ (D.duS w : ℝ) := fun w => Nat.cast_nonneg _
  have hdpos : ∀ w, (0 : ℝ) < (D.duS w : ℝ) := by
    intro w
    rcases (hd0 w).lt_or_eq with h | h
    · exact h
    · have := hR w; rw [← h, div_zero] at this; exact absurd this (lt_irrefl _)
  have hDs : 0 < D.what₂.Dstar := by
    have := hR u
    rwa [div_pos_iff_of_pos_right (hdpos u)] at this

  have hdd : (D.duS u : ℝ) ≤ C0 ^ 2 * (D.duS u' : ℝ) := by
    have h1 := (hwin u).2
    have h2 := (hwin u').1
    rw [D.GamP_eq u] at h1
    rw [D.GamP_eq u'] at h2
    rw [div_le_iff₀ (by linarith)] at h2
    calc (D.duS u : ℝ) ≤ (D.mem D.u₀).A.GamP ^ (-2 : ℤ) * D.what₂.Dstar * C0 := h1
      _ ≤ ((D.duS u' : ℝ) * C0) * C0 := mul_le_mul_of_nonneg_right h2 (by linarith)
      _ = C0 ^ 2 * (D.duS u' : ℝ) := by ring
  have hRR : D.what₂.Dstar / (D.duS u' : ℝ) ≤ C0 ^ 2 * (D.what₂.Dstar / (D.duS u : ℝ)) := by
    rw [div_le_iff₀ (hdpos u')]
    have : C0 ^ 2 * (D.what₂.Dstar / (D.duS u : ℝ)) * (D.duS u' : ℝ) =
        D.what₂.Dstar * ((C0 ^ 2 * (D.duS u' : ℝ)) / (D.duS u : ℝ)) := by ring
    rw [this]
    have h1 : 1 ≤ (C0 ^ 2 * (D.duS u' : ℝ)) / (D.duS u : ℝ) := by
      rw [le_div_iff₀ (hdpos u)]; linarith
    nlinarith
  have hAA : A u' ≤ Real.exp (2 * x) * C0 ^ 2 * A u := by
    have h1 : A u' ≤ Real.exp x * (D.what₂.Dstar / (D.duS u' : ℝ)) := by
      have := (ha u').1
      have h2 : Real.exp x * (Real.exp (-x) * A u') = A u' := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      rw [← h2]
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    have h3 := (ha u).2
    calc A u' ≤ Real.exp x * (D.what₂.Dstar / (D.duS u' : ℝ)) := h1
      _ ≤ Real.exp x * (C0 ^ 2 * (D.what₂.Dstar / (D.duS u : ℝ))) :=
          mul_le_mul_of_nonneg_left hRR (Real.exp_pos _).le
      _ ≤ Real.exp x * (C0 ^ 2 * (Real.exp x * A u)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (2 * x) * C0 ^ 2 * A u := by
          rw [two_mul, Real.exp_add]; ring
  have hC1 : 0 < C1 := by
    have hne : Nonempty D.what₂.Tau := by
      rw [← Fintype.card_pos_iff, sza_card_Tau]; omega
    obtain ⟨τ⟩ := hne
    have := hb u u τ
    rw [div_self (sza_tcrit_pos D u τ).ne'] at this
    linarith
  have hPP : P u ≤ C1 ^ (D.R.k * D.R.f) * P u' := by
    have h1 : ∀ τ, Tcrit D u τ ^ D.R.k ≤ C1 ^ D.R.k * Tcrit D u' τ ^ D.R.k := by
      intro τ
      have := hb u u' τ
      rw [div_le_iff₀ (sza_tcrit_pos D u' τ)] at this
      rw [← mul_pow]
      exact pow_le_pow_left₀ (sza_tcrit_pos D u τ).le this _
    calc P u ≤ ∏ τ, (C1 ^ D.R.k * Tcrit D u' τ ^ D.R.k) :=
          Finset.prod_le_prod (fun τ _ => (pow_pos (sza_tcrit_pos D u τ) _).le) (fun τ _ => h1 τ)
      _ = C1 ^ (D.R.k * D.R.f) * P u' := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, sza_card_Tau, ← pow_mul]

  have hkf2 : 2 ≤ D.R.k * D.R.f := by nlinarith
  have hx2 : 2 * x ≤ ((D.R.k * D.R.f : ℕ) : ℝ) := by
    have h2 : (2 : ℝ) ^ ((3 : ℝ) - D.R.k) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
      have : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk5
      linarith
    have hk : (5 : ℝ) ≤ D.R.k := by exact_mod_cast hk5
    have hf : (0 : ℝ) ≤ D.R.f := Nat.cast_nonneg _
    push_cast
    rw [hx]
    nlinarith
  have hsm : Real.exp (2 * x) * C0 ^ 2 ≤ (C0 * Real.exp 1) ^ (D.R.k * D.R.f) := by
    rw [mul_pow, mul_comm]
    apply mul_le_mul (pow_le_pow_right₀ hC0 hkf2) _ (Real.exp_pos _).le (by positivity)
    rw [← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 hx2
  have hmain : Tr D u ^ (D.R.k * D.R.f) ≤ (C1 * (C0 * Real.exp 1) * Tr D u') ^ (D.R.k * D.R.f) := by
    have h1 : Tr D u ^ (D.R.k * D.R.f) * A u ≤ (C1 * (C0 * Real.exp 1) * Tr D u') ^ (D.R.k * D.R.f) * A u := by
      calc Tr D u ^ (D.R.k * D.R.f) * A u = P u := hAP u
        _ ≤ C1 ^ (D.R.k * D.R.f) * P u' := hPP
        _ = C1 ^ (D.R.k * D.R.f) * (Tr D u' ^ (D.R.k * D.R.f) * A u') := by rw [hAP u']
        _ ≤ C1 ^ (D.R.k * D.R.f) * (Tr D u' ^ (D.R.k * D.R.f) * (Real.exp (2 * x) * C0 ^ 2 * A u)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hAA (pow_pos (sza_Tr_pos D u') _).le
        _ = C1 ^ (D.R.k * D.R.f) * Tr D u' ^ (D.R.k * D.R.f) * A u * (Real.exp (2 * x) * C0 ^ 2) := by ring
        _ ≤ C1 ^ (D.R.k * D.R.f) * Tr D u' ^ (D.R.k * D.R.f) * A u * (C0 * Real.exp 1) ^ (D.R.k * D.R.f) := by
            apply mul_le_mul_of_nonneg_left hsm
            have := hApos u
            have := sza_Tr_pos D u'
            positivity
        _ = (C1 * (C0 * Real.exp 1) * Tr D u') ^ (D.R.k * D.R.f) * A u := by
            simp only [mul_pow]; ring
    exact le_of_mul_le_mul_right h1 (hApos u)
  have hle : Tr D u ≤ C1 * (C0 * Real.exp 1) * Tr D u' := by
    have hpos : 0 ≤ C1 * (C0 * Real.exp 1) * Tr D u' := by
      have := sza_Tr_pos D u'
      have : 0 < C0 := by linarith
      positivity
    exact (pow_le_pow_iff_left₀ (sza_Tr_pos D u).le hpos (by omega)).1 hmain
  rw [div_le_iff₀ (sza_Tr_pos D u')]
  exact hle
end Formalism.MainNotions.BridgeLemma
