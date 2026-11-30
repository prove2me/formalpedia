-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_proof_c2870cc35169
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:37:49.122599+00:00
-- url     : https://prove2.me/submissions/9b8dc7db-209e-4d05-916a-abd7f031f732

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Theorems.hex_da.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_contDiff_evalMap_1e0b3adc237d
import Theorems.hex_da.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_eval_torusSmul_5f6a49841168
import Theorems.hex_e7.hex_48.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_torusSmul_mem_mcPts_69b9195d6243
import Theorems.hex_3d.hex_21.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571
import Theorems.hex_62.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_vertFactor_eq_40cfd8ddd9b5
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open VertFactorSmooth
namespace GroundTheory.Heights₂.Heights.LowerBoundFree
namespace VertFactorSmooth
theorem _root_.solution (hPos : VertFactorPos.Statement) : VertFactorSmooth.Statement := by
  intro II Ψ _ K _ ι _ Ω _ _ E _ _ D p hp
  refine ⟨fun z hz c hc => ?_, fun z hz => ?_⟩
  · obtain ⟨dG, dH, G, H, hG, hH, hdeg, hrel, hHz⟩ := exists_forms D hp hz
    have hcz := torusSmul_mem_mcPts D.arith.2.1.2.1 hz hc
    have hprod : ∀ d : K → ℕ, ∏ k, c k ^ d k ≠ 0 := fun d =>
      Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
    rw [vertFactor_eq D hp hcz hG hH hdeg hrel (by rw [eval_torusSmul hH]; exact mul_ne_zero (hprod _) hHz),
      vertFactor_eq D hp hz hG hH hdeg hrel hHz, eval_torusSmul hG, eval_torusSmul hH, ← hdeg,
      mul_div_mul_comm, norm_mul, norm_div, norm_prod, norm_prod, ← Finset.prod_div_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [norm_pow, norm_pow, zpow_sub₀ (norm_ne_zero_iff.2 (hc k)), zpow_natCast, zpow_natCast]
  · obtain ⟨dG, dH, G, H, hG, hH, hdeg, hrel, hHz⟩ := exists_forms D hp hz
    have hpos := hPos II Ψ K ι Ω E D p hp z hz
    rw [vertFactor_eq D hp hz hG hH hdeg hrel hHz] at hpos
    have hGz : eval z (map (Int.castRingHom ℂ) G) ≠ 0 := by
      intro h
      rw [h, zero_div, norm_zero] at hpos
      exact lt_irrefl _ hpos
    have hcG := contDiff_evalMap G
    have hcH := contDiff_evalMap H
    refine ⟨{w | eval w (map (Int.castRingHom ℂ) H) ≠ 0 ∧ eval w (map (Int.castRingHom ℂ) G) ≠ 0}, ?_,
      fun w => ‖eval w (map (Int.castRingHom ℂ) G) / eval w (map (Int.castRingHom ℂ) H)‖, ?_, ?_⟩
    · refine IsOpen.mem_nhds ?_ ⟨hHz, hGz⟩
      exact (isOpen_ne_fun hcH.continuous continuous_const).inter (isOpen_ne_fun hcG.continuous continuous_const)
    · intro w hw
      have hd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun w => eval w (map (Int.castRingHom ℂ) G) * (eval w (map (Int.castRingHom ℂ) H))⁻¹) w :=
        hcG.contDiffAt.mul (hcH.contDiffAt.inv hw.1)
      simp only [← div_eq_mul_inv] at hd
      exact (hd.norm ℝ (div_ne_zero hw.2 hw.1)).contDiffWithinAt
    · rintro w ⟨hw, hwS⟩
      exact vertFactor_eq D hp hwS hG hH hdeg hrel hw.1
end VertFactorSmooth
end GroundTheory.Heights₂.Heights.LowerBoundFree
