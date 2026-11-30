-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.sg_le_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:46:00.436907+00:00
-- url     : https://prove2.me/submissions/3d4d93d4-5347-4432-8332-2b3039aa9d1c

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
import Theorems.hex_e1.hex_cc.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_two_rank_mul_Q_le
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_58.hex_1c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_ba
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m) (aTop : Fin (segS X.TT j) → ℕ) (ha : ∀ i, (X.a : ℝ) ≤ aTop i)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) aTop b) (i : Fin (segS X.TT j))
    (hsg : (b.sg i : ℝ) ≤ 2 * (X.seg C0 CE1 CE2 j).La * ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) / ((X.m : ℝ) + 1)) :
    b.sg i ≤ coarseC X.p (X.seg C0 CE1 CE2 j) aTop b i := by
  obtain ⟨hP0, hpd0, hQj, hQ, hPQ⟩ := h.levels j i
  have hcb := coarse_bounds (aTop i) (X.p ^ (segG X.TT j - (segDists X.TT j).get i)) (b.ry i)
    (fun c => (hd.1 i c).2) (hd.2.2 i).1 (hd.2.2 i).2
  have hk0 : 0 < X.k := by linarith [h.k5]
  have hQj0 : (0 : ℝ) < ((X.p ^ segG X.TT j : ℕ) : ℝ) := lt_of_lt_of_le hP0 hPQ
  have hA0 : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) ≤ ((X.a : ℝ) - X.E0 C0 CE1 CE2) / ((X.p ^ segG X.TT j : ℕ) : ℝ) :=
    Int.floor_le _
  have hA0' : ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.a := by
    rw [le_div_iff₀ hQj0] at hA0
    linarith [h.E0nn]
  have hLa0 : 0 ≤ X.La C0 := by linarith [h.La1]
  have h4 : 4 * X.La C0 ≤ X.k := by nlinarith [h.LaN, h.N2]
  have hsg' : (b.sg i : ℝ) * X.k ≤ 2 * X.La C0 * ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) := by
    rw [le_div_iff₀ (by exact hk0)] at hsg
    exact hsg
  have hsg0 : (0 : ℝ) ≤ (b.sg i : ℝ) := Nat.cast_nonneg _

  have h5 : (b.sg i : ℝ) * ((X.p ^ segG X.TT j : ℕ) : ℝ) * X.k ≤ X.k * X.a / 2 := by
    have e1 : (b.sg i : ℝ) * X.k * ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤
        2 * X.La C0 * ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * ((X.p ^ segG X.TT j : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hsg' hQj0.le
    have e2 : 2 * X.La C0 * (((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) * ((X.p ^ segG X.TT j : ℕ) : ℝ)) ≤
        2 * X.La C0 * X.a := mul_le_mul_of_nonneg_left hA0' (by linarith)
    have e3 : 4 * X.La C0 * X.a ≤ X.k * X.a := mul_le_mul_of_nonneg_right h4 h.apos.le
    linarith
  have h6 : (b.sg i : ℝ) * ((X.p ^ segG X.TT j : ℕ) : ℝ) ≤ X.a / 2 := by
    have : (b.sg i : ℝ) * ((X.p ^ segG X.TT j : ℕ) : ℝ) * X.k ≤ X.a / 2 * X.k := by linarith
    exact le_of_mul_le_mul_right this hk0
  have h7 : (b.sg i : ℝ) * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤ X.a / 2 :=
    le_trans (mul_le_mul_of_nonneg_left hPQ hsg0) h6
  have h8 : X.k * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤ X.a / 2 := by
    have e1 := mul_le_mul_of_nonneg_left (le_trans hPQ hQ) hk0.le
    have e2 := h.two_rank_mul_Q_le hH
    have e3 := h.ba
    linarith
  have h9 : (b.sg i : ℝ) * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) <
      (coarseC X.p (X.seg C0 CE1 CE2 j) aTop b i : ℝ) *
        ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) := by
    have e1 : (aTop i : ℝ) - X.k * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) <
      (coarseC X.p (X.seg C0 CE1 CE2 j) aTop b i : ℝ) *
        ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) := hcb.2
    have e2 := ha i
    linarith
  have h10 : (b.sg i : ℝ) < (coarseC X.p (X.seg C0 CE1 CE2 j) aTop b i : ℝ) := lt_of_mul_lt_mul_right h9 hP0.le
  exact le_of_lt (by exact_mod_cast h10)
end Formalism.MainNotions.ColumnSystems.Pf
