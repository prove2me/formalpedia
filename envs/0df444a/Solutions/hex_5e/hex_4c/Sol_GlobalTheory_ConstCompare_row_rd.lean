-- Prove2me | solution 1 for GlobalTheory.ConstCompare.row_rd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:19:28.003586+00:00
-- url     : https://prove2.me/submissions/98090bbd-abd9-42bc-be7c-d66b3453965d

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_f3.hex_0b.Thm_GlobalTheory_ConstCompare_rdE_nonneg
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_aa.hex_43.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_f_pos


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
theorem _root_.solution (D : D7) (h : (2 * (D.R.f : ℝ) * (D.R.m : ℝ)) ^ 4 ≤ D.host.rdE ^ 3) :
    2 * (D.R.f : ℝ) * D.R.m ≤ D.host.rdE := by
  have hf : (1 : ℝ) ≤ D.R.f := by exact_mod_cast DimensionConstantBounds.f_pos D
  have hm : (2 : ℝ) ≤ D.R.m := by exact_mod_cast D.R.two_le_m
  have h1 : (1 : ℝ) ≤ 2 * (D.R.f : ℝ) * D.R.m := by nlinarith
  have h2 : (2 * (D.R.f : ℝ) * D.R.m) ^ 3 ≤ D.host.rdE ^ 3 :=
    (pow_le_pow_right₀ h1 (by norm_num)).trans h
  exact le_of_pow_le_pow_left₀ (by norm_num) (rdE_nonneg D) h2
end GlobalTheory.ConstCompare
