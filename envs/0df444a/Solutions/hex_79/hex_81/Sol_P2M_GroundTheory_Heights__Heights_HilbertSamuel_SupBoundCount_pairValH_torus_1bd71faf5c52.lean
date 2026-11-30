-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_pairValH_torus_1bd71faf5c52
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:43.063337+00:00
-- url     : https://prove2.me/submissions/d678dcac-7a6b-4652-95df-a4131730c6c3

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_54.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_eval_map_int_rat_db48bc9ddd12
import Theorems.hex_00.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_prod_unitDeg_187492e16860
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_52.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundBlock_eval_torus_blockDeg_99e08add66f7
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) {n : ℕ} {f f' : MRing ι}
    (hf : IsMultiHomog f (blockDeg d.k₀ n)) (hf' : IsMultiHomog f' (blockDeg d.k₀ n))
    (c : K → ℂ) (z : (Σ k, ι k) → ℂ) (hc : ∀ k, c k ≠ 0) :
    pairValH d.A n (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) f') (fun p => c p.1 * z p) =
      pairValH d.A n (map (Int.castRingHom ℚ) f) (map (Int.castRingHom ℚ) f') z := by
  simp only [pairValH, eval_map_int_rat]
  rw [SupBoundBlock.eval_torus_blockDeg hf, SupBoundBlock.eval_torus_blockDeg hf', d.A.smul c z hc, d.deg,
    prod_unitDeg]
  set u := c d.k₀ ^ n
  set w := eval z (map (Int.castRingHom ℂ) f)
  set w' := eval z (map (Int.castRingHom ℂ) f')
  have hu : u * starRingEnd ℂ u = ((‖c d.k₀‖ ^ (2 * n) : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm n 2]
  have hne : ((‖c d.k₀‖ ^ (2 * n) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero _ (norm_ne_zero_iff.2 (hc d.k₀))
  calc u * w * starRingEnd ℂ (u * w') / (((‖c d.k₀‖ * d.A.h z) ^ (2 * n) : ℝ) : ℂ)
      = (u * starRingEnd ℂ u) * (w * starRingEnd ℂ w') /
          (((‖c d.k₀‖ ^ (2 * n) : ℝ) : ℂ) * ((d.A.h z ^ (2 * n) : ℝ) : ℂ)) := by
        rw [map_mul, mul_pow]
        push_cast
        ring
    _ = w * starRingEnd ℂ w' / ((d.A.h z ^ (2 * n) : ℝ) : ℂ) := by
        rw [hu]
        exact mul_div_mul_left _ _ hne
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
