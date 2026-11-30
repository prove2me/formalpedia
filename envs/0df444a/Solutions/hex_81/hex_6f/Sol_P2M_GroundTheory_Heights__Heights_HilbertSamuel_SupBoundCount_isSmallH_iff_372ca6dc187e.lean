-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isSmallH_iff_372ca6dc187e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:46:20.002134+00:00
-- url     : https://prove2.me/submissions/b008c5b1-6223-45a1-9066-fc1b49d643c2

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals
import Theorems.hex_b1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_mul__e45397fb456c
import Theorems.hex_a3.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_sub__7bdf1c33b9c1
import Theorems.hex_c8.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_isMultiHomog_one__87498b94019e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_cf.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_mConeMap_eq_of_isMultiHomog_e20c57d5fac0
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
theorem _root_.solution (d : HSMBlockDatum D K ι Ω) (n : ℕ) {F : MRing ι} (hF : IsMultiHomog F (blockDeg d.k₀ n)) :
    IsSmallH (mCoordIdeal d.y) d.y d.A n (aeval d.y F) ↔
      ∀ z ∈ mcPts (mCoordIdeal d.y), ‖eval z (map (Int.castRingHom ℂ) F)‖ ≤ d.A.h z ^ n := by
  constructor
  · intro h z hz
    have := h (blockDeg d.k₀ n) 0 F 1 z hF isMultiHomog_one'
      (fun k => by by_cases hk : k = d.k₀ <;> simp [d.deg, blockDeg, unitDeg, hk]) (by simp) hz
    simpa using this
  · intro h dg dh g g' z hg hg' hdeg hval hz
    have hdg : dg = blockDeg d.k₀ n + dh := by
      funext k
      have := hdeg k
      rw [d.deg] at this
      by_cases hk : k = d.k₀
      · subst hk
        simp only [unitDeg, if_true, mul_one] at this
        simp only [Pi.add_apply, blockDeg, if_true]
        omega
      · simp only [unitDeg, hk, if_false, mul_zero, add_zero] at this
        simp only [Pi.add_apply, blockDeg, hk, if_false, zero_add]
        omega
    have hmh : IsMultiHomog (g - F * g') dg := isMultiHomog_sub' hg (hdg ▸ isMultiHomog_mul' hF hg')
    have hy : aeval d.y (g - F * g') = 0 := by rw [map_sub, map_mul, hval, sub_self]
    have hmem : g - F * g' ∈ mCoordIdeal d.y := by
      show mConeMap d.y _ = 0
      rw [ProjLine.mConeMap_eq_of_isMultiHomog d.y hmh, hy, map_zero, zero_mul]
    have h0 := hz.2 _ hmem
    rw [map_sub, map_mul, eval_sub, eval_mul, sub_eq_zero] at h0
    rw [h0, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
