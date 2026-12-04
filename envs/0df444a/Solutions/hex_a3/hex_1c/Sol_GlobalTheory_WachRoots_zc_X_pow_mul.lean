-- Prove2me | solution 1 for GlobalTheory.WachRoots.zc_X_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:20.448729+00:00
-- url     : https://prove2.me/submissions/69048ff4-9bf7-4989-add1-04b3f34991aa

import Mathlib
import Definitions.hex_a7.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOfMulEqOne
import Definitions.hex_e1.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffExpSub
import Definitions.hex_32.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionLinesOfLatticeAtLevels
import Definitions.hex_c4.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachLatticeExpansionAtLowLevelPoints
import Definitions.hex_da.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeAtLevelsIffUpToLevel
import Definitions.hex_66.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusMatrixFrameAtPrimitiveRootFactor
import Theorems.hex_17.hex_a3.Thm_GlobalTheory_SenLines_Coords_zc_nat
import Theorems.hex_38.hex_de.Thm_GlobalTheory_SenLines_Coords_zc_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.WachRoots
open PowerSeries GlobalTheory.SenLines GlobalTheory.SenLines.Coords GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries GlobalTheory.WachPlace
variable {F M : Type} [Field F] [AddCommGroup M] [Module F M]
namespace GlobalTheory.WachRoots
theorem _root_.solution (c : F⟦X⟧) (m : ℕ) (j : ℤ) : zc (X ^ m * c) (j + m) = zc c j := by
  rcases lt_or_ge j 0 with h | h
  · rw [zc_neg c h]
    unfold zc
    split_ifs with h'
    · rw [coeff_X_pow_mul', if_neg (by omega)]
    · rfl
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [← Nat.cast_add, zc_nat, zc_nat, coeff_X_pow_mul]
end GlobalTheory.WachRoots
