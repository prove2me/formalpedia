-- Prove2me | solution 1 for GlobalTheory.Mean4.exists_exactAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:49.087995+00:00
-- url     : https://prove2.me/submissions/8fd7d1a9-2bae-4364-9654-5273f882eb41

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_2f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSumDecompositionHomogeneousStatement
import Definitions.hex_3a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimitsOfShiftFunctionalsStatement
import Definitions.hex_7f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaIndependentOfEmbeddingStatement
import Definitions.hex_1e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RemainderSumConvergesStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactAsymptoticExists
import Theorems.hex_46.hex_44.Thm_GlobalTheory_Mean4_comb_isHomogeneous_of_cof
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ee.hex_b5.Thm_GlobalTheory_T_kappa_independent_of_embedding
import Theorems.hex_f1.hex_a6.Thm_GlobalTheory_T_limits_of_shift_functionals
import Theorems.hex_23.hex_8f.Thm_GlobalTheory_T_power_sum_decomposition_homogeneous
import Theorems.hex_29.hex_9a.Thm_GlobalTheory_T_remainder_sum_converges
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4
namespace GlobalTheory.Mean4
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), ∀ (Φ : ℝ → Fn Y) (hh : Fn Y), 0 < Y.vol → ShapeF Φ hh → Change Φ → ∀ B₀ : ℝ, 2 ≤ B₀ → ∃ a b : ℝ, ExactAt Φ hh B₀ a b := by
  intro D Y Φ hh hvol hS hC B₀ hB₀
  haveI hT : Nonempty D.what₂.Tau := Fintype.card_pos_iff.1 (by
    rw [D.what₂.card_Tau]; unfold Ranks.f Ranks.n; positivity)
  obtain ⟨τ₀⟩ := id hT
  obtain ⟨al, be, hE⟩ := hS
  set a : ℕ → ℝ := fun B => al B + ∑ p ∈ newPrimes Y B₀ B, Real.log p / ((p : ℝ) - 1) with ha
  set b : ℕ → ℝ := fun B => be B - ∑ p ∈ newPrimes Y B₀ B, Real.log p / Y.N * kap Y p τ₀ with hb
  have key : ∀ Q, Cof Y Q → ∀ᶠ B : ℕ in atTop,
      Φ B₀ (comb Y Q) = Y.vol * (hh (comb Y Q) - a B * shAll Y (comb Y Q) - b B * totAll Y (comb Y Q)) +
        (∑ p ∈ newPrimes Y B₀ B, restTerm Y p Q) +
        (Φ B (comb Y Q) - Y.vol * (hh (comb Y Q) - al B * shAll Y (comb Y Q) - be B * totAll Y (comb Y Q))) := by
    intro Q hQ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B₀] with B hB
    rw [hC B₀ B hB₀ hB Q hQ]
    have hk : ∀ p : ℕ, (∑ τ, kap Y p τ * totF τ (comb Y Q)) = kap Y p τ₀ * totAll Y (comb Y Q) := by
      intro p
      unfold totAll
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun τ _ => by rw [GlobalTheory.T.kappa_independent_of_embedding D Y p τ τ₀])
    simp only [hk, ha, hb]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have e1 : ∑ p ∈ newPrimes Y B₀ B, -(Real.log p / ((p : ℝ) - 1)) * Y.vol * shAll Y (comb Y Q) =
        -(∑ p ∈ newPrimes Y B₀ B, Real.log p / ((p : ℝ) - 1)) * Y.vol * shAll Y (comb Y Q) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib]
    have e2 : ∑ p ∈ newPrimes Y B₀ B, Real.log p / Y.N * Y.vol * (kap Y p τ₀ * totAll Y (comb Y Q)) =
        (∑ p ∈ newPrimes Y B₀ B, Real.log p / Y.N * kap Y p τ₀) * (Y.vol * totAll Y (comb Y Q)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun p _ => by ring)
    rw [e1, e2]
    ring
  obtain ⟨A, b₀, hA, hb₀⟩ := GlobalTheory.T.limits_of_shift_functionals D.what₂.Tau Y.N Y.j a b Y.j_pos Y.j_lt (by
    intro F hF
    obtain ⟨Q, hQ, hFQ⟩ := GlobalTheory.T.power_sum_decomposition_homogeneous D.what₂.Tau Y.N F hF
    have hQ' : Cof Y Q := hQ
    have hFQ' : F = comb Y Q := hFQ
    obtain ⟨L, hL⟩ := GlobalTheory.T.remainder_sum_converges D Y B₀ Q (by linarith)
    have h0 := hE F hF
    refine ⟨hh F - (Φ B₀ F - L - 0) / Y.vol, ?_⟩
    refine (tendsto_const_nhds.sub (((tendsto_const_nhds.sub hL).sub h0).div_const Y.vol)).congr' ?_
    filter_upwards [key Q hQ'] with B hB
    rw [← hFQ'] at hB
    change _ = a B * shAll Y F + b B * totAll Y F
    rw [hB]
    field_simp
    ring)
  refine ⟨A, b₀, fun Q hQ => ?_⟩
  have h0 := hE _ (comb_isHomogeneous_of_cof Y Q hQ)
  have h1 := ((tendsto_const_nhds (x := Φ B₀ (comb Y Q))).sub
    ((((tendsto_const_nhds (x := hh (comb Y Q))).sub (hA.mul_const (shAll Y (comb Y Q)))).sub
      (hb₀.mul_const (totAll Y (comb Y Q)))).const_mul Y.vol)).sub h0
  rw [sub_zero] at h1
  refine h1.congr' ?_
  filter_upwards [key Q hQ] with B hB
  linarith
end GlobalTheory.Mean4
