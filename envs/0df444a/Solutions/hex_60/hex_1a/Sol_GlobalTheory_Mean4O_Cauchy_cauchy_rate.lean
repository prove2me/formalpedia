-- Prove2me | solution 1 for GlobalTheory.Mean4O.Cauchy.cauchy_rate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:46:09.475831+00:00
-- url     : https://prove2.me/submissions/e2361cd1-3617-4cf8-aaa9-4cfb6ea4a2cc

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralTailBoundExistsStatement
import Definitions.hex_c0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralContinuityEstimateStatement
import Definitions.hex_83.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopIntersectionDifferenceFormula
import Definitions.hex_92.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamilyRegularityCauchyEstimate
import Theorems.hex_44.hex_e3.Thm_GlobalTheory_Mean4O_Cauchy_continuous_of_smooth
import Theorems.hex_49.hex_a4.Thm_GlobalTheory_Mean4O_Cauchy_smooth_sub
import Theorems.hex_f5.hex_3c.Thm_GlobalTheory_Mean4O_Cauchy_comb_of_leviEq
import Theorems.hex_c1.hex_16.Thm_GlobalTheory_Mean4O_Cauchy_first_chern_form_levi_sum
import Theorems.hex_26.hex_6c.Thm_GlobalTheory_Mean4O_Cauchy_top_sub_le
import Theorems.hex_c1.hex_6c.Thm_GlobalTheory_Mean4O_Cauchy_rate_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_81.hex_b2.Thm_GlobalTheory_ChernLevineNirenberg_continuous_of_smooth
import Theorems.hex_66.hex_8e.Thm_GlobalTheory_T_mixed_integral_continuity_estimate
import Theorems.hex_ee.hex_3f.Thm_GlobalTheory_T_mixed_integral_tail_bound_exists
import Theorems.hex_45.hex_ec.Thm_ReciprocityTheory_AnForm_M_PLC_continuous_of_smooth
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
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
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Cauchy
namespace GlobalTheory.Mean4O.Cauchy
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y), (∀ c, (T.F c).FamR Y.j) → ∀ Λ : ℝ, ∃ C : ℝ, ∀ (B : ℝ) (c : Y.Comp) (u : Wt Y), DomL Y.j u → ‖u‖ ≤ Λ → ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ R R' : ℝ, Real.exp 2 ≤ R → R ≤ R' → |T.fR B c u s R - T.fR B c u s R'| ≤ C * Real.log R ^ (dimY Y + 1) / Real.sqrt R := by
  intro D Y T hF Λ
  choose K hK using fun c => hF c Λ
  choose C hC using fun c σ => GlobalTheory.T.mixed_integral_tail_bound_exists _ _ ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ)
    ((T.M c).bd σ) (K c)
  let G : Y.Comp → ℝ := fun c =>
    (dimY Y + 1 : ℝ) * ((T.M c).κ * ∑ σ, (3 * K c) ^ dimY Y * (4 * K c * |C c σ|))
  refine ⟨∑ c, |G c|, fun B c u hu hΛ s hs R R' hR hR' => ?_⟩
  have hR2 : Real.exp 2 ≤ R' := hR.trans hR'
  have h0 : 0 < R := lt_of_lt_of_le (Real.exp_pos _) hR
  have hl : 2 ≤ Real.log R := by rw [Real.le_log_iff_exp_le h0]; exact hR
  have k1 := hK c u hu hΛ s hs R hR
  have k2 := hK c u hu hΛ s hs R' hR2
  have hK0 : 0 ≤ K c := by
    obtain ⟨-, ⟨-, _, _, h, -⟩, -⟩ := k1 0
    exact (abs_nonneg _).trans (h 0).2
  have hq : 0 ≤ Real.log R ^ (dimY Y + 1) / Real.sqrt R := by positivity
  have hsq : Real.exp 1 ≤ Real.sqrt R := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_nat_mul]; simpa using hR
  have hc : ∀ R₁, Real.exp 2 ≤ R₁ → ∀ σ, Comb ((T.M c).A σ) ((T.M c).Z σ) ((T.M c).r σ) ((T.M c).Om σ) (K c)
      ((T.K B c).c1 (T.L B c u + s • T.a B c + (T.K B c).ar ((T.F c).phR R₁ u)) σ) := fun R₁ h₁ σ =>
    comb_of_leviEq ((T.K B c).firstChern_isPotential _ σ)
      (first_chern_form_levi_sum _ _ _ s _ (fun σ => (hK c u hu hΛ s hs R₁ h₁ σ).1) σ (T.th_pot c u σ) (T.a_pot c σ)
        (T.c1_L B c u σ) (T.firstChern_leviEq_constant B c σ)) (hK c u hu hΛ s hs R₁ h₁ σ).2.1
  have main := top_sub_le (T.K B c) (T.L B c u + s • T.a B c) ((T.F c).phR R u) ((T.F c).phR R' u)
    (fun σ => (k1 σ).1) (fun σ => (k2 σ).1) _ (hc R hR) (hc R' hR2)
    (fun σ => (3 * K c) ^ dimY Y * (4 * K c * |C c σ|) * (Real.log R ^ (dimY Y + 1) / Real.sqrt R)) (by
      intro σ P hP
      have h := GlobalTheory.T.mixed_integral_continuity_estimate _ _ _ _ _ _ ((T.M c).bd σ) (K c) (C c σ) hK0 (hC c σ) P
        ((T.F c).phR R' u σ - (T.F c).phR R u σ) (2 * K c / R) (2 * K c) (Real.sqrt R) hP
        (continuous_of_smooth (smooth_sub (k2 σ).1 (k1 σ).1)) (by positivity) (by positivity) hsq
        (fun x hx hr => by
          have a1 := ((k1 σ).2.2 x hx).2 hr
          have a2 := ((k2 σ).2.2 x hx).2 (hr.trans (Real.sqrt_le_sqrt hR'))
          have a3 : K c / R' ≤ K c / R := div_le_div_of_nonneg_left hK0 h0 hR'
          have a4 : 2 * K c / R = K c / R + K c / R := by ring
          rw [abs_le] at a1 a2 ⊢
          rw [Pi.sub_apply]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
        (fun x hx _ => by
          have a1 := ((k1 σ).2.2 x hx).1
          have a2 := ((k2 σ).2.2 x hx).1
          rw [abs_le] at a1 a2 ⊢
          rw [Pi.sub_apply]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
      refine h.trans ?_
      exact (mul_le_mul_of_nonneg_left (rate_le (C := C c σ) (dimY Y) hK0 hR)
        (pow_nonneg (show 0 ≤ 3 * K c by linarith) (dimY Y))).trans_eq (mul_assoc _ _ _).symm)
  have hG : G c ≤ ∑ c, |G c| :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun c => |G c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ c))
  calc _ ≤ _ := main
    _ = G c * (Real.log R ^ (dimY Y + 1) / Real.sqrt R) := by
        simp only [G, ← Finset.sum_mul]; ring
    _ ≤ (∑ c, |G c|) * (Real.log R ^ (dimY Y + 1) / Real.sqrt R) := mul_le_mul_of_nonneg_right hG hq
    _ = _ := by ring
end GlobalTheory.Mean4O.Cauchy
