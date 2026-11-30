-- Prove2me | solution 1 for GlobalTheory.RowLaw.IsEnd.bilinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T07:02:58.198125+00:00
-- url     : https://prove2.me/submissions/24690c91-ebec-405e-ae2b-d1b2164949c0

import Mathlib
import Definitions.hex_e9.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_NondegenerateCharts
import Definitions.hex_12.hex_2c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieSelf
import Definitions.hex_5a.hex_ea.Def_Formalism_LocalToGlobal_CharacterGerms_BlockAdmissibleChart
import Definitions.hex_78.hex_07.Def_Formalism_LocalToGlobal_CharacterGerms_NegMem
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_27.hex_49.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_HasTeich
import Definitions.hex_9b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_IntegralGaugeBilinearTermOfTypeNe
import Theorems.hex_16.hex_0b.Thm_GlobalTheory_RowLaw_bexp_degree
import Theorems.hex_e9.hex_96.Thm_GlobalTheory_RowLaw_hAt_order
import Theorems.hex_f0.hex_8c.Thm_GlobalTheory_RowLaw_coeff_mvExp_two
import Theorems.hex_b7.hex_af.Thm_GlobalTheory_RowLaw_RLaw_constantCoeff_endP
import Theorems.hex_42.hex_84.Thm_GlobalTheory_RowLaw_RLaw_coeff_single_endP
import Theorems.hex_c8.hex_52.Thm_GlobalTheory_RowLaw_coeff_bexp_mul_X
import Theorems.hex_32.hex_3b.Thm_GlobalTheory_RowLaw_coeff_bexp_X_mul
import Theorems.hex_45.hex_fb.Thm_GlobalTheory_RowLaw_two_le_order_hAt
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism.IncomingBounds Formalism.L2.FormalSeriesBounds MvPowerSeries
open GlobalTheory GlobalTheory.RowLaw
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
variable {Y : RawChart C d I κ} {V : VF C}
namespace GlobalTheory.RowLaw
namespace IsEnd
theorem _root_.solution (h : RLaw Y V) {M M' : Matrix κ κ C} (hE : IsEnd Y V M M') (s t : κ) :
    V.Ge 0 (∑ x, coeff (bexp x t) Y.h * M x s - ∑ y, coeff (bexp s y) Y.h * M' y t) := by
  have hg : ∀ (j : Fin 2) x, constantCoeff (gp C κ j x) = 0 := fun j x => constantCoeff_X _
  have h0 := hE.2.2 (bexp s t)
  rw [coeff_mvExp_two (nat_le_order fun e he => by
    rw [map_sub, two_le_order_hAt h (h.constantCoeff_endP M (hg 0)) (hg 1) e he,
      two_le_order_hAt h (hg 0) (h.constantCoeff_endP M' (hg 1)) e he, sub_zero]) _ (bexp_degree s t),
    map_sub] at h0
  have hlt : (((bexp s t).degree : ℕ) : ℕ∞) < ((3 : ℕ) : ℕ∞) := by
    rw [bexp_degree]; exact_mod_cast (by omega : 2 < 3)
  have h1 := coeff_of_lt_order (lt_of_lt_of_le hlt
    (hAt_order Y h.axes (h.constantCoeff_endP M (hg 0)) (hg 1)))
  have h2 := coeff_of_lt_order (lt_of_lt_of_le hlt
    (hAt_order Y h.axes (hg 0) (h.constantCoeff_endP M' (hg 1))))
  rw [map_sub, sub_eq_zero, map_sum] at h1 h2
  rw [h1, h2] at h0
  have hX : ∀ (j : Fin 2) (y s : κ), coeff (Finsupp.single (j, s) 1) (gp C κ j y) = if s = y then 1 else 0 := by
    intro j y s
    unfold gp
    rw [coeff_X]
    simp only [(Finsupp.single_left_injective one_ne_zero).eq_iff, Prod.mk.injEq, true_and]
  convert h0 using 2
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : ∀ y, coeff (bexp s t) (endP Y M (gp C κ (0 : Fin 2)) x * gp C κ 1 y) =
        if y = t then M x s else 0 := fun y => by
      rw [show gp C κ (1 : Fin 2) y = X (1, y) from rfl, coeff_bexp_mul_X, h.coeff_single_endP M (hg 0)]
      simp [hX]
    simp [this]
  · rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∀ x, coeff (bexp s t) (gp C κ 0 x * endP Y M' (gp C κ (1 : Fin 2)) y) =
        if x = s then M' y t else 0 := fun x => by
      rw [show gp C κ (0 : Fin 2) x = X (0, x) from rfl, coeff_bexp_X_mul, h.coeff_single_endP M' (hg 1)]
      simp [hX]
    simp [this]
end IsEnd
end GlobalTheory.RowLaw
