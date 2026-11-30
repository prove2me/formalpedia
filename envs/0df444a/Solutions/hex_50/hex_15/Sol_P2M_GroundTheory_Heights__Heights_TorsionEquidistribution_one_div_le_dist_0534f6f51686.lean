-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_one_div_le_dist_0534f6f51686
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:14:59.447397+00:00
-- url     : https://prove2.me/submissions/f786af33-cc83-4404-829b-c75d0a77054a

import Mathlib
import Definitions.hex_17.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Statements
import Definitions.hex_e4.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_PTorsionEquidistribution
import Theorems.hex_bc.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_eq_zero_of_nsmul_eq_zero_of_norm_lt_46bdeb906ac5
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MeasureTheory Filter Metric Set Topology
noncomputable section
open GroundTheory.Heights₂.Heights.TorsionEquidistribution
namespace GroundTheory.Heights₂.Heights.TorsionEquidistribution
theorem _root_.solution {n m : ℕ} (hm : 0 < m) {x y : Fin n → AddCircle (1 : ℝ)}
    (hx : x ∈ torusTorsion n m) (hy : y ∈ torusTorsion n m) (hxy : x ≠ y) :
    1 / (m : ℝ) ≤ dist x y := by
  by_contra h
  rw [not_le] at h
  apply hxy
  funext i
  have hi : ‖x i - y i‖ < 1 / m := by
    rw [← dist_eq_norm]; exact lt_of_le_of_lt (dist_le_pi_dist x y i) h
  have hx' : m • x = 0 := hx
  have hy' : m • y = 0 := hy
  have h0 : m • (x i - y i) = 0 := by
    have h1 := congrFun hx' i
    have h2 := congrFun hy' i
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2
    rw [smul_sub, h1, h2, sub_zero]
  exact sub_eq_zero.1 (eq_zero_of_nsmul_eq_zero_of_norm_lt hm h0 hi)
end GroundTheory.Heights₂.Heights.TorsionEquidistribution
