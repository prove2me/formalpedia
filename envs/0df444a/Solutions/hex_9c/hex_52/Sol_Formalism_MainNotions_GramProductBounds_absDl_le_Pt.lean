-- Prove2me | solution 1 for Formalism.MainNotions.GramProductBounds.absDl_le_Pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:45.699131+00:00
-- url     : https://prove2.me/submissions/a9d3c8ad-f8a2-4abf-9b70-30d217c21241

import Definitions.hex_2c.hex_3d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramFlagFamilyOfPositive
import Definitions.hex_e2.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GramProductLeHeightBoundTwo
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_18.hex_25.Thm_Formalism_MainNotions_GramProductBounds_le_prod_max


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.GramProductBounds
open NumberField Module IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.LatticeGluingRadicals
  Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)
namespace Formalism.MainNotions.GramProductBounds
theorem _root_.solution {b C : ℝ} (hb : 0 < b) (Z : GramM D) (τ : D.what₂.Tau) {l : ℕ}
    (hl : l ∈ Finset.Icc 1 (D.R.rS + 1)) :
    Cnt.absDl D Z l τ ≤ b ^ (C * (D.R.m : ℝ) ^ 2) * Pt D b C Z τ := by
  have hH2 : 0 < b ^ (C * (D.R.m : ℝ) ^ 2) := Real.rpow_pos_of_pos hb _
  calc Cnt.absDl D Z l τ
      = b ^ (C * (D.R.m : ℝ) ^ 2) * (Cnt.absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)) := by field_simp
    _ ≤ b ^ (C * (D.R.m : ℝ) ^ 2) * max 1 (Cnt.absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) hH2.le
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (le_prod_max hl (fun l => Cnt.absDl D Z l τ / b ^ (C * (D.R.m : ℝ) ^ 2))) hH2.le
end Formalism.MainNotions.GramProductBounds
