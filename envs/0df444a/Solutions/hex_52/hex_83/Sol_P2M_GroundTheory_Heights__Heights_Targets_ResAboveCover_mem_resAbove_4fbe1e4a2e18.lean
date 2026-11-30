-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_mem_resAbove_4fbe1e4a2e18
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:52:18.01229+00:00
-- url     : https://prove2.me/submissions/73f41e55-67f3-406a-ac9d-72696103ac21

import Mathlib
import Definitions.hex_54.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsResAboveCover
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_48.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PResAboveCover
import Theorems.hex_0e.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Targets_ResAboveCover_sameOrbit_symm_e7ebec169076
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Topology Filter ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets
namespace ResAboveCover
theorem _root_.solution {P J : Ideal (MRing ι)} {e n : ℕ} (R : AnLogRes P J e)
    (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) {y : Fin n → ℂ} {z : (Σ k, ι k) → ℂ}
    (hz : Ψ (segre z) = Fin.cons 1 y) {x : R.X} (h : SameOrbit z (R.lift x x)) :
    x ∈ resAbove R Ψ y (segre z) := by
  obtain ⟨c, hc, hl⟩ := ResAboveCover.sameOrbit_symm h
  have ht : (∏ k, c k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => hc k
  have hseg : segre (R.lift x x) = (∏ k, c k) • segre z := by
    rw [hl]
    funext i
    simp [segre, Finset.prod_mul_distrib]
  have hΨ : Ψ (segre (R.lift x x)) = (∏ k, c k) • (Fin.cons 1 y : Fin (n + 1) → ℂ) := by
    rw [hseg, map_smul, hz]
  refine ⟨funext fun i => ?_, ?_⟩
  · simp only [projCoord, hΨ, Pi.smul_apply, smul_eq_mul, Fin.cons_succ, Fin.cons_zero, mul_one]
    field_simp
  · show (Ψ (segre (R.lift x x)) 0)⁻¹ • segre (R.lift x x) = segre z
    rw [hΨ, hseg, smul_smul]
    simp only [Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one, inv_mul_cancel₀ ht, one_smul]
end ResAboveCover
end GroundTheory.Heights₂.Heights.Targets
