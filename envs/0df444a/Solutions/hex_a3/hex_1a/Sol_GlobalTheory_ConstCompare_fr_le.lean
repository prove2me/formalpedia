-- Prove2me | solution 1 for GlobalTheory.ConstCompare.fr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:48.480147+00:00
-- url     : https://prove2.me/submissions/252afb50-6332-4139-b381-b83dd7b73930

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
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
open GlobalTheory GlobalTheory.ConstCompare
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.IndefiniteRowSideFullHecke
variable {D : D7}
namespace GlobalTheory.ConstCompare
theorem _root_.solution (L : SizeData₂ D) {C : ℝ} (hC : 2 * L.Ct ≤ C) : (D.R.f : ℝ) * D.R.r ≤ L.sc.x ^ C := by
  have hx : 0 < L.sc.x := by linarith [L.sc.one_lt_alt]
  have h1 := D.R.rank_add_five_le
  have h2 := D.R.f_le_k
  have h3 := D.R.two_le_m
  have hr : (D.R.r : ℝ) ≤ D.R.t := by
    have : D.R.r ≤ D.R.t := by unfold Ranks.r; omega
    exact_mod_cast this
  have hf : (D.R.f : ℝ) ≤ D.R.t := by
    have : D.R.f ≤ D.R.t := by unfold Ranks.f Ranks.n; omega
    exact_mod_cast this
  have ht := L.t_win.2
  calc (D.R.f : ℝ) * D.R.r ≤ L.sc.x ^ L.Ct * L.sc.x ^ L.Ct :=
        mul_le_mul (hf.trans ht) (hr.trans ht) (Nat.cast_nonneg _) (Real.rpow_nonneg hx.le _)
    _ = L.sc.x ^ (2 * L.Ct) := by rw [← Real.rpow_add hx]; congr 1; ring
    _ ≤ L.sc.x ^ C := Real.rpow_le_rpow_of_exponent_le L.sc.one_lt_alt.le hC
end GlobalTheory.ConstCompare
