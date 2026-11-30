-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.tail_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:04:18.021145+00:00
-- url     : https://prove2.me/submissions/194c3494-77cc-49f3-b7c4-6ec17cdf06cf

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Theorems.hex_dc.hex_2a.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_core
import Theorems.hex_2f.hex_5f.Thm_Formalism_MainNotions_ColumnSystems_Pf_tail_num
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_58.hex_1c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_ba
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_7e.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQ
import Theorems.hex_a9.hex_b6.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kb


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
open Formalism.MainNotions.G Function
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (hCD : ChainDimAt) (hNB : NumBranchAt) (h880 : 880 ≤ C0)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X)
    (hP : PairCountAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) (hW : NotKeptWtAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    TailAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by
  intro X _ hD hI hc j rz ry hd A hA1 hA2
  have S := hstd X hD hI hc
  have hk5 := S.k5
  have hkQ := S.kQ le_rfl
  have hQ1 := S.Q1
  have hkb := S.kb
  have hb1 : 1 ≤ X.b' := by nlinarith [pow_pos (show (0 : ℝ) < X.k by linarith) 3, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hk5 3]
  have hka : X.k ≤ X.a := le_trans (le_mul_of_one_le_right (by linarith) hb1) hkb
  have hb9 : 9 ≤ X.b' := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hk5 3]
  have ha9 : (9 : ℝ) ≤ X.a := le_trans hb9 S.ba
  have hnum := tail_num X.a X.k C0 X.N1 ha9 (by linarith) hka S.N1pos h880 S.loga
  have hLa : X.La C0 = C0 * (X.N1 : ℝ) ^ 2 * Real.log X.a := rfl
  refine tail_core hCD hNB X.p (X.La C0) X.m A _ _ ((8 * (X.a : ℝ)) ^ (4 * (X.N1 + 1) ^ 2))
    (Real.exp (2 - X.La C0 / 5) * (8 * (X.a : ℝ) + X.k) ^ ((2 * X.N1 + 2) ^ 2)) _ (by positivity)
    (hP X hD hI hc j rz ry hd A hA1 hA2) (hW X hD hI hc j rz ry hd A hA1 hA2) ?_
  rw [hLa]
  exact hnum
end Formalism.MainNotions.ColumnSystems.Pf
