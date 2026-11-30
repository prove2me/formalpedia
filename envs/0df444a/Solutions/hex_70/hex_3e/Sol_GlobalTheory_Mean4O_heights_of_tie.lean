-- Prove2me | solution 1 for GlobalTheory.Mean4O.heights_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:30:15.801741+00:00
-- url     : https://prove2.me/submissions/cd04a7a5-ec0e-4462-ae8f-31edb45a25b3

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a8.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPolynomialEqZeroOfIsOpen
import Definitions.hex_af.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GapNonnegOfDominant
import Definitions.hex_53.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightsOfParts
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizePositiveHeightsOfTie
import Theorems.hex_98.hex_e4.Thm_GlobalTheory_Mean4O_norm_le_of_supAbs_le
import Theorems.hex_56.hex_ba.Thm_GlobalTheory_Mean4O_norm_sh_le
import Theorems.hex_2d.hex_91.Thm_GlobalTheory_Mean4O_sh_gaps
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_71.Thm_GlobalTheory_Mean4_heights_of_parts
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
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (A : SlopeTestRemainingChoices Y) (H : Ht Y) (h1 : HtCmp A H) (h2 : HtInt H)
    (h3 : HtBd H) (h4 : HtUp A H) : Heights A := by
  obtain ⟨s₀, hs₀, C₁, h1⟩ := h1
  obtain ⟨C₂, h2⟩ := h2
  obtain ⟨C₃, hC₃, hA, h3⟩ := h3
  choose Z hZ C₄ h4 using h4
  refine GlobalTheory.Mean4.heights_of_parts D Y A (fun y => y ∈ H.int) H.falt H.hA fun c₀ hc₀ => ?_
  have hd := norm_nonneg A.dir
  set S := ∑ c, |C₄ c| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have a1 := le_abs_self C₁
  have a1' := abs_nonneg C₁
  have a2 := le_abs_self C₂
  have a2' := abs_nonneg C₂
  set C := |C₁| + |C₂| + C₃ + 3 * S with hC
  refine ⟨min (min s₀ 1) (min c₀ (1 / (4 * (‖A.dir‖ + 1)))), by positivity, C, by linarith,
    fun B hB u t hu hu1 ht htt hg hc => ?_⟩
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  simp only [le_min_iff] at htt
  obtain ⟨⟨t1, t2⟩, t3, t4⟩ := htt
  rw [le_div_iff₀ (by positivity)] at t4
  have t5 : 4 * (t : ℝ) * ‖A.dir‖ ≤ 1 := by nlinarith
  have t6 : (t : ℝ) ^ 2 ≤ t := by nlinarith
  have t7 : (0 : ℝ) < (t : ℝ) ^ 2 := by positivity
  obtain ⟨hdom, hgap⟩ := sh_gaps A u t c₀ ht' t3 t5 hg hc
  have hun := norm_le_of_supAbs_le Y u 1 hu1
  have hn : ‖A.sh u ((t : ℝ) ^ 2)‖ ≤ 2 := by
    have := norm_sh_le A u _ t7.le
    have := mul_le_mul_of_nonneg_right t6 hd
    nlinarith
  have hcmp := h1 B hB u (t ^ 2) hu hun (by positivity) (by push_cast; linarith) (by push_cast; exact hdom)
  push_cast at hcmp
  have lB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have lBt : 0 ≤ Real.log (B / (t : ℝ) ^ 2) := Real.log_nonneg (by rw [le_div_iff₀ t7]; linarith)
  have b1 : C₁ * Real.log B ≤ C * Real.log B := mul_le_mul_of_nonneg_right (by linarith) lB
  refine ⟨fun y hy => ?_, fun y hy => ⟨by linarith [hA y], ?_⟩, fun c => ⟨Z c, hZ c, fun y hy => ?_⟩⟩
  · have e1 := (hcmp y).2.2 hy
    have e2 := h2 _ hdom hn (t / 2) (by linarith) hgap y hy
    have e3 : 0 ≤ Real.log (2 + max (H.falt y) 0) := Real.log_nonneg (by linarith [le_max_right (H.falt y) 0])
    have e4 : C₂ * Real.log (2 + max (H.falt y) 0) ≤ C * Real.log (2 + max (H.falt y) 0) :=
      mul_le_mul_of_nonneg_right (by linarith) e3
    have e5 := mul_le_mul_of_nonneg_left (hA y) t7.le
    have e6 : (t : ℝ) ^ 2 * C₃ ≤ C₃ := mul_le_of_le_one_left (by linarith) (by linarith)
    linarith
  · have e1 := (hcmp y).1
    have e2 := h3 _ hdom hn y hy
    have e0 := hA y
    have e3 : 0 ≤ Real.log (2 + C₃ + H.hA y) := Real.log_nonneg (by linarith)
    have e4 : Real.log (2 + C₃ + H.hA y) ≤ Real.log (2 + C + H.hA y) := Real.log_le_log (by linarith) (by linarith)
    have e5 : C₃ * Real.log (2 + C₃ + H.hA y) ≤ C * Real.log (2 + C + H.hA y) :=
      mul_le_mul (by linarith) e4 e3 (by linarith)
    have e6 : C₁ * Real.log (B / (t : ℝ) ^ 2) ≤ C * Real.log (B / (t : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) lBt
    linarith
  · have e1 := (hcmp y).2.1
    obtain ⟨e2, e3⟩ := h4 c y hy
    have e0 : 0 ≤ C₄ c := (abs_nonneg _).trans e2
    have e4 := (abs_le.1 (e3 (A.sh u ((t : ℝ) ^ 2)))).2
    have e5 := mul_le_mul_of_nonneg_left hn e0
    have e6 := mul_le_mul_of_nonneg_left (abs_le.1 e2).2 t7.le
    have e7 : (t : ℝ) ^ 2 * C₄ c ≤ C₄ c := mul_le_of_le_one_left e0 (by linarith)
    have e8 : |C₄ c| ≤ S := Finset.single_le_sum (f := fun c => |C₄ c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c)
    have e9 := le_abs_self (C₄ c)
    linarith
end GlobalTheory.Mean4O
