-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockL2Norm_le_one_of_sup_bound_313d2bef57e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:26:46.553812+00:00
-- url     : https://prove2.me/submissions/91d0007f-dd79-497f-bad8-e2845820ba0a

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_73.hex_06.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_integrable_blockPt_fa812dea64e2
import Theorems.hex_d1.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_conjPt_mem_mcPts_311f65fbc8d3
import Theorems.hex_39.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockPt_mem_f2a69c99b67e
import Theorems.hex_df.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_continuousOn_a409454ac6e4
import Theorems.hex_34.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_ratio_torus_104f342a7b78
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) (n : ℕ) {F : MRing ι} (hF : IsMultiHomog F (blockDeg d.k₀ n))
    (h : ∀ z ∈ mcPts (mCoordIdeal d.y), ‖eval z (map (Int.castRingHom ℂ) F)‖ ≤ d.A.h z ^ n) :
    blockL2Norm d n F ≤ 1 := by
  have := d.vol.1
  have hi := integrable_blockPt d (Φ := fun z => (‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n) ^ 2)
    ((ratio_continuousOn d F n).pow 2) fun c z hc => by rw [ratio_torus d hF c z hc]
  have hle : ∀ z ∈ mcPts (mCoordIdeal d.y),
      (‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n) ^ 2 ≤ 1 := by
    intro z hz
    have hp : 0 < d.A.h z ^ n := pow_pos (d.A.pos z hz.1) n
    have h1 : ‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n ≤ 1 := (div_le_one hp).2 (h z hz)
    have h0 : 0 ≤ ‖eval z (map (Int.castRingHom ℂ) F)‖ / d.A.h z ^ n := by positivity
    nlinarith
  have h1 : ∫ x, (‖eval (blockPt d x) (map (Int.castRingHom ℂ) F)‖ / d.A.h (blockPt d x) ^ n) ^ 2 ∂d.dV ≤ 1 :=
    calc _ ≤ ∫ _, (1 : ℝ) ∂d.dV := integral_mono hi.1 (integrable_const _) fun x => hle _ (blockPt_mem d x)
      _ = 1 := by simp
  have h2 : ∫ x, (‖eval (conjPt (blockPt d x)) (map (Int.castRingHom ℂ) F)‖ /
      d.A.h (conjPt (blockPt d x)) ^ n) ^ 2 ∂d.dV ≤ 1 :=
    calc _ ≤ ∫ _, (1 : ℝ) ∂d.dV := integral_mono hi.2 (integrable_const _)
          fun x => hle _ (conjPt_mem_mcPts (blockPt_mem d x))
      _ = 1 := by simp
  rw [blockL2Norm]
  calc Real.sqrt _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
    _ = 1 := Real.sqrt_one
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
