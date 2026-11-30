-- Prove2me | solution 1 for GlobalTheory.ConstCompare.domAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:06:37.323281+00:00
-- url     : https://prove2.me/submissions/173f8e22-bb98-4742-b742-c7873daaff61

import Mathlib
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DimensionConstantBounds
import Definitions.hex_1c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_XLeOfSqLeFMulR
import Theorems.hex_8c.hex_28.Thm_GlobalTheory_ConstCompare_lamStar_eq
import Theorems.hex_2c.hex_dd.Thm_GlobalTheory_ConstCompare_PN_eq
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_ConstCompare_normShift_eq
import Theorems.hex_c2.hex_01.Thm_GlobalTheory_ConstCompare_Z_eq
import Theorems.hex_64.hex_a7.Thm_GlobalTheory_ConstCompare_PU_eq
import Theorems.hex_f6.hex_2f.Thm_GlobalTheory_ConstCompare_PO_eq
import Theorems.hex_81.hex_41.Thm_GlobalTheory_ConstCompare_flipOneTwo_eq_sizeConstantAtWeight
import Theorems.hex_72.hex_7c.Thm_GlobalTheory_ConstCompare_weight_constant_eq_dimension_constant
import Theorems.hex_ef.hex_cb.Thm_GlobalTheory_ConstCompare_log_bad_le_lamStar
import Theorems.hex_04.hex_b7.Thm_GlobalTheory_IndefiniteRowSideFullHecke_DimensionConstantBounds_Z_eq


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
theorem _root_.solution (L : SizeData₂ D) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (nW : ℕ) (CP : ℝ) :
    WeightAlgebra.DomAt D L j nW CP ↔
      (10 ^ 3 ≤ CP ∧ (1 * CP) ^ 20 ≤ DimensionConstantBounds.Z L ∧
        DimensionConstantBounds.PU D ≤ DimensionConstantBounds.grade L CP 1 ∧ DimensionConstantBounds.LamStar D ≤ DimensionConstantBounds.grade L CP 1 ∧
        DimensionConstantBounds.PN L ≤ DimensionConstantBounds.grade L CP 1 ∧ DimensionConstantBounds.PO L ≤ DimensionConstantBounds.grade L CP 2 ∧
        (DimensionConstantBounds.n0 D j : ℝ) ≤ DimensionConstantBounds.grade L CP 3 ∧ DimensionConstantBounds.sizeConstantAtWeight D nW ≤ DimensionConstantBounds.grade L CP 4 ∧
        DimensionConstantBounds.DivisibilityWeightConstant D ≤ DimensionConstantBounds.grade L CP 10) := by
  unfold WeightAlgebra.DomAt DimensionConstantBounds.grade
  rw [PU_eq, flipOneTwo_eq_sizeConstantAtWeight, weight_constant_eq_dimension_constant D h1 h2, PN_eq, PO_eq, normShift_eq, Z_eq, pow_one, one_mul,
    show (10 : ℝ) ^ 3 = 1000 by norm_num]
  have hb := log_bad_le_lamStar D
  have hN : (D.host.condN : ℝ) = D.host.QS * (D.host.q : ℝ) * D.host.d := by
    rw [show D.host.condN = D.host.QS * D.host.q * D.host.d from rfl]; push_cast; ring
  rw [← hN] at hb
  rw [lamStar_eq] at hb ⊢
  constructor
  · rintro ⟨a, b, c, d, -, e, f, g, h, i⟩
    exact ⟨a, b, e, c, d, f, g, h, i⟩
  · rintro ⟨a, b, e, c, d, f, g, h, i⟩
    exact ⟨a, b, c, d, hb.trans c, e, f, g, h, i⟩
end GlobalTheory.ConstCompare
