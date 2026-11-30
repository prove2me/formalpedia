-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.size_bounds_of_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:47:38.831788+00:00
-- url     : https://prove2.me/submissions/b63e365a-b2a7-40eb-8dfc-f92c1403f689

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution {D : D7} (L : SizeData₂ D) (S : SizesAt L) (hx : 4 ≤ L.sc.x) :
    L.sc.x ^ ((2 : ℝ) / 5) ≤ D.R.m ∧ L.sc.L ≤ L.sc.x ^ ((2 : ℝ) / 5) ∧ (3 : ℝ) ≤ D.R.n ∧
    Real.log D.R.n ≤ 3 * Real.log L.sc.x ∧ Real.log D.host.q ≤ L.sc.L ∧ Real.log D.host.d ≤ L.sc.L := by
  have he0 := L.sc.eps_pos
  have he1 := L.sc.eps_lt
  have hx1 : 1 ≤ L.sc.x := by linarith
  have hx0 : 0 < L.sc.x := by linarith
  obtain ⟨hn1, hn2⟩ := S.1
  have hm := S.2.1.1
  have hQD := S.2.2.2.2.2.2.1
  have hq := hQD.2.2.1
  have hd := hQD.2.2.2.2.1
  unfold szTh at *
  have hn0 : 0 < (D.R.n : ℝ) := by
    have : 1 ≤ D.R.n := D.R.ord_pos
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ hm
    unfold Scale.delta1
    have h1 : L.sc.x * L.sc.x ^ (-(L.sc.eps / 8)) = L.sc.x ^ (1 + -(L.sc.eps / 8)) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith
  · unfold Scale.L
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith
  · refine le_trans ?_ hn1
    have h1 : L.sc.x ^ (2 : ℝ) ≤ L.sc.x ^ (2 + 8 * L.sc.eps - L.sc.eps / 100) := by
      apply Real.rpow_le_rpow_of_exponent_le hx1
      linarith
    refine le_trans ?_ h1
    rw [Real.rpow_two]
    nlinarith
  · have h1 := Real.log_le_log hn0 hn2
    rw [Real.log_rpow hx0] at h1
    have h2 := Real.log_nonneg hx1
    have h3 : (2 + 8 * L.sc.eps + L.sc.eps / 100) * Real.log L.sc.x ≤ 3 * Real.log L.sc.x :=
      mul_le_mul_of_nonneg_right (by linarith) h2
    linarith
  · refine le_trans hq ?_
    unfold Scale.L
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith
  · refine le_trans hd ?_
    unfold Scale.L
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith
end Formalism.MainNotions.flipTwoThree
