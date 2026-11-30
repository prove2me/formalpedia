-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cn_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:45:35.455224+00:00
-- url     : https://prove2.me/submissions/ec5606ed-8c28-4e0d-bde3-33a91b0bddb9

import Definitions.hex_3b.hex_19.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnOneLtRd
import Definitions.hex_f0.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CndRefine
import Definitions.hex_c0.hex_f4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnTwoPowMul
import Theorems.hex_ff.hex_cb.Thm_Formalism_MainNotions_LeviCoordinates_cn_two_pow_mul
import Theorems.hex_04.hex_e5.Thm_Formalism_MainNotions_LeviCoordinates_cn_two_qq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f7.hex_50.Thm_Formalism_HermitianLatticeCounting_Final_CuspThresholdCounts_nearTotalAbs
import Theorems.hex_2b.hex_7e.Thm_Formalism_HermitianLatticeCounting_Final_NearFarVolumeBounds_logVolumeBound
import Theorems.hex_69.hex_1f.Thm_Formalism_HermitianLatticeCounting_Final_S7_deltaSmall
import Theorems.hex_2b.hex_39.Thm_Formalism_MainNotions_BridgeLemma_CData_e_one_nonneg
import Theorems.hex_0c.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_CData_fdegAll_nonneg
import Theorems.hex_01.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_CData_qq_spec
import Theorems.hex_97.hex_c0.Thm_Formalism_MainNotions_BridgeLemma_one_le_autInst_f
import Theorems.hex_e5.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_one_le_discriminant_root
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_9d.hex_78.Thm_Formalism_MainNotions_LeviCoordinates_CSize_near_le
import Theorems.hex_c8.hex_3d.Thm_Formalism_MainNotions_LeviCoordinates_cn_kappa_le
import Theorems.hex_ee.hex_31.Thm_Formalism_MainNotions_LeviCoordinates_cn_sum_types_le
import Theorems.hex_6a.hex_6b.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_le_half
import Theorems.hex_bd.hex_16.Thm_Formalism_MainNotions_LeviCoordinates_cnd_tauS_pos
import Theorems.hex_98.hex_59.Thm_Formalism_MainNotions_LeviCoordinates_cnd_two_le_Y
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : ∃ cb c₂ : ℝ, 0 < cb ∧ 0 < c₂ ∧ ∀ Cv Cres A C₁ : ℝ, 1 ≤ Cv → 1 ≤ A → 1 ≤ C₁ → ∃ n₁ : ℕ,
    ∀ (X : CData) (S : CSize X) (n₀ : ℕ) (C cε : ℝ), n₁ ≤ X.I.n → 1 ≤ n₀ → X.HypC n₀ A C cb → 1 ≤ X.qq → 0 < cε →
    cε ≤ 1 / 90000 → S.Strata → S.Density → S.KappaVol Cv → cn_ResBound X Cres →
    S.NearCount (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) (3 * Real.sqrt ((X.I.n : ℝ) * Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f)) →
    X.NearStep (Formalism.HermitianLatticeCounting.S7.epsN cε X.I.n X.I.f) c₂ 1 (S.Mod C₁) := by
  obtain ⟨cb, c₂, hcb, hc₂, hT⟩ := Formalism.HermitianLatticeCounting.Final.CuspThresholdCounts.nearTotalAbs (1 / 8) (by norm_num)
  refine ⟨cb, c₂, hcb, hc₂, fun Cv Cres A C₁ hCv hA hC₁ => ?_⟩
  obtain ⟨n₁, hκ⟩ := cn_kappa_le Cv Cres hCv
  obtain ⟨n₂, hT⟩ := hT (2 * C₁) A (by linarith) hA
  refine ⟨max (max n₁ n₂) 5, fun X S n₀ C cε hn hn₀ hXC hq1 hcε hcε2 hS hD hK hR hN => ?_⟩
  have hX := hXC.1
  have hn1 : n₁ ≤ X.I.n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n₂ ≤ X.I.n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn5 : 5 ≤ X.I.n := le_trans (le_max_right _ _) hn
  obtain ⟨-, hq2⟩ := X.qq_spec hX
  have hY : 2 ≤ cn_Y X := cnd_two_le_Y X hn₀ hX
  have hf := one_le_autInst_f X.I
  obtain ⟨d1, -, -, -⟩ := Formalism.HermitianLatticeCounting.Final.S7.deltaSmall X.I.n X.qq X.I.f cε (by omega) hf hq2 hcε hcε2
  have hp : X.I.IsPosType X.e := hX.1.2.2.2.2.2.2.1.2.2.2.1
  set M : ℝ := fdegAll X.I X.σ X.w * (X.e 1).re with hM
  have hM0 : 0 ≤ M := mul_nonneg X.fdegAll_nonneg (X.e_one_nonneg hp)
  set E : ℝ := Real.exp (-(c₂ * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) with hE
  set vol : ℝ := X.I.vol X.μf X.fund with hvol
  have hvol0 : 0 ≤ vol := ENNReal.toReal_nonneg
  have hts0 : 0 < cn_tauS X C₁ := cnd_tauS_pos X C₁ hY
  have hts : cn_tauS X C₁ ≤ 1 / 2 := cnd_tauS_le_half X hC₁ hq1 hY
  have hmain := S.near_le hS hD hN hX hts0 hts (cn_two_qq X hX hn5) (by positivity) d1
  unfold CData.NearStep
  refine le_trans hmain ?_
  have hDs : 1 * E * X.Ds = M * vol * E := by
    unfold CData.Ds AutInst.Dstar
    rw [hM, hvol]
    ring
  rw [← hE, hDs]
  refine le_trans (cn_sum_types_le X.qq _ (ENNReal.ofReal (M * vol * E / 2 ^ X.qq)) fun J hJ c => ?_) (cn_two_pow_mul _).le
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hJ
  have a1 := hκ X S n₀ A hn1 hX hK hR J c h1 h2
  have hjq : ∀ x, c.blocksFun x ≤ X.qq := fun x => by
    have : c.blocksFun x ≤ ∑ y, c.blocksFun y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    rw [c.sum_blocksFun] at this
    exact le_trans this h2
  obtain ⟨-, -, a2⟩ := Formalism.HermitianLatticeCounting.Final.NearFarVolumeBounds.logVolumeBound c.length X.qq X.I.f c.blocksFun C₁ (cn_Y X) hC₁ hY hq1 hjq
  have hg1 : (1 : ℝ) ≤ (X.g : ℝ) := by exact_mod_cast hX.1.2.2.2.2.2.2.2.1
  have a3 := hT X.I.n X.qq J c.length X.I.f X.I.rd X.g X.b hn2 hq2 (c.length_pos_of_pos h1) c.length_le h2 hf hXC.2.2.1
    hX.1.2.2.1 hg1 hX.1.2.2.2.2.2.2.2.2.1 (one_le_discriminant_root X.I) hX.1.2.2.2.1 hXC.2.2.2
  set k' : ℝ := Real.exp (-(1 / 8 * (J : ℝ) * (X.I.n : ℝ) * (X.I.f : ℝ) * Real.log (X.I.n : ℝ))) with hk'
  set P : ℝ := ∏ a, (2 * (X.I.f : ℝ) * c.blocksFun a * Real.log (1 / (2 * cn_tauS X C₁))) with hP
  set P' : ℝ := (2 * C₁ * (X.I.f : ℝ) * (X.qq : ℝ) ^ 2 * Real.log (cn_Y X)) ^ c.length with hP'
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun a _ => by
    have : 0 ≤ Real.log (1 / (2 * cn_tauS X C₁)) := Real.log_nonneg (by
      rw [le_div_iff₀ (by positivity)]; linarith)
    positivity
  have hPP : P ≤ P' := a2
  have hk0 : 0 ≤ k' := (Real.exp_pos _).le
  calc ENNReal.ofReal M * (ENNReal.ofReal (vol * S.kap J c) * (2 * ENNReal.ofReal P))
      ≤ ENNReal.ofReal M * (ENNReal.ofReal (vol * k') * (ENNReal.ofReal 2 * ENNReal.ofReal P')) := by
        have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
        rw [← e2]
        gcongr
    _ = ENNReal.ofReal (M * (vol * k' * (2 * P'))) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hM0]
    _ ≤ ENNReal.ofReal (M * vol * E / 2 ^ X.qq) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have a4 : k' * (2 * P') ≤ E / 2 ^ X.qq := by
          rw [le_div_iff₀ (by positivity)]
          calc k' * (2 * P') * 2 ^ X.qq = 2 ^ X.qq * (2 * k') * P' := by ring
            _ ≤ E := a3
        calc M * (vol * k' * (2 * P')) = M * vol * (k' * (2 * P')) := by ring
          _ ≤ M * vol * (E / 2 ^ X.qq) := mul_le_mul_of_nonneg_left a4 (by positivity)
          _ = _ := by ring
end Formalism.MainNotions.LeviCoordinates
