-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Std.Hc2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:20.911778+00:00
-- url     : https://prove2.me/submissions/907fbed8-0724-493e-bb72-e1e3dc3c591a

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1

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
theorem _root_.solution (S : Std C0 Cde CE1 CE2 H X) (hH : 0 ≤ H) : H * (X.k ^ 3 * X.Q ^ 2 * X.c * X.Y) ≤ X.b' := by
  have hS := S.Hc
  have hQ := Q1 S
  have hN := S.N2
  have hk0 : 0 ≤ X.k := by have := k5 S; linarith
  have hY0 : 0 ≤ X.Y := by have := S.Y1; linarith
  have hQ2 : 1 ≤ X.Q ^ 2 := by nlinarith
  have hNQ : 1 ≤ X.N * X.Q ^ 2 := by nlinarith
  have hw : 0 ≤ H * X.k ^ 3 * X.Q ^ 2 * (X.c : ℝ) * X.Y :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hH (pow_nonneg hk0 3)) (pow_nonneg (by linarith) 2))
      (Nat.cast_nonneg _)) hY0
  have h' := mul_le_mul_of_nonneg_left hNQ hw
  nlinarith
end Formalism.MainNotions.ColumnSystems.Pf.Std
