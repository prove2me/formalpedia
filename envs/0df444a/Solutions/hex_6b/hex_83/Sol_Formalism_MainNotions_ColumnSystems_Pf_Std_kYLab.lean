-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.kYLab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T09:58:05.130081+00:00
-- url     : https://prove2.me/submissions/9f33e212-d58b-476a-aeb2-092db565cf10

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5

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
open Formalism.MainNotions.ColumnSystems.Pf.Std
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf.Std
theorem _root_.solution (S : Std C0 Cde CE1 CE2 H X) : X.k * X.Y * X.La C0 * X.b' ≤ X.a := by
  have hk0 : 0 ≤ X.k := by have := k5 S; linarith
  have hY := S.Y1
  have hLa := S.La1
  have hN := S.N2
  have hlog := S.loga
  have hYN : 1 ≤ X.Y * X.N := by nlinarith
  have hv : 1 * 1 ≤ X.Y * X.N * Real.log X.a := mul_le_mul hYN hlog zero_le_one (by linarith)
  have hu : 0 ≤ X.k * X.Y * X.La C0 :=
    mul_nonneg (mul_nonneg hk0 (by linarith)) (by linarith)
  have h1 : X.k * X.Y * X.La C0 * (1 * 1) ≤ X.k * X.Y * X.La C0 * (X.Y * X.N * Real.log X.a) :=
    mul_le_mul_of_nonneg_left hv hu
  have h2 : X.k * X.Y * X.La C0 ≤ X.a / X.b' := by
    have := S.ab
    nlinarith
  rw [le_div_iff₀ S.bpos] at h2
  exact h2
end Formalism.MainNotions.ColumnSystems.Pf.Std
