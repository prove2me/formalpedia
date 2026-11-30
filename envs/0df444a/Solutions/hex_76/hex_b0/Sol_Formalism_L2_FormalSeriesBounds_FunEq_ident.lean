-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.ident
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:55:35.060198+00:00
-- url     : https://prove2.me/submissions/3a520f3c-9c57-4203-8590-67a93678539b

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
import Theorems.hex_e7.hex_4f.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_sum_constantCoeff
import Theorems.hex_b7.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_constantCoeff
import Theorems.hex_82.hex_c6.Thm_Formalism_L2_FormalSeriesBounds_FunEq_ex_nsmul
import Theorems.hex_a9.hex_02.Thm_Formalism_L2_FormalSeriesBounds_FunEq_UU_eq
import Theorems.hex_be.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_FunEq_hph2
import Theorems.hex_9d.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_FunEq_eval_height_constantCoeff
import Theorems.hex_44.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_FunEq_QQ_eq
import Theorems.hex_18.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_add
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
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
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FunEq
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ} {V : VF C} {O : Type} [CommRing O] [StarRing O]
namespace Formalism.L2.FormalSeriesBounds.FunEq
theorem _root_.solution (Y : FBChart C V O dd) :
    UU Y (SS Y.B.G) * QQ Y = UU Y (p3 1) * UU Y (p3 2) * Y.B.ph2 ^ V.l := by
  have hm := triple_multiplication_constantCoeff Y.B.G V.l
  set a := ev (n := 3) ![m3 Y.B.G V.l, SS Y.B.G] Y.h with ha
  set b1 := ev (n := 3) ![m3 Y.B.G V.l, p3 1] Y.h with hb1
  set b2 := ev (n := 3) ![m3 Y.B.G V.l, p3 2] Y.h with hb2
  set c0 := ev (n := 3) ![p3 0, SS Y.B.G] Y.h with hc0
  set c1 := ev (n := 3) ![p3 0, p3 1] Y.h with hc1
  set c2 := ev (n := 3) ![p3 0, p3 2] Y.h with hc2
  have za : constantCoeff a = 0 := eval_height_constantCoeff Y hm (triple_sum_constantCoeff _)
  have zb1 : constantCoeff b1 = 0 := eval_height_constantCoeff Y hm (z0p3 1)
  have zb2 : constantCoeff b2 = 0 := eval_height_constantCoeff Y hm (z0p3 2)
  have zc0 : constantCoeff c0 = 0 := eval_height_constantCoeff Y (z0p3 0) (triple_sum_constantCoeff _)
  have zc1 : constantCoeff c1 = 0 := eval_height_constantCoeff Y (z0p3 0) (z0p3 1)
  have zc2 : constantCoeff c2 = 0 := eval_height_constantCoeff Y (z0p3 0) (z0p3 2)
  have zs : ∀ (c : C) (f : PS C 3 dd), constantCoeff f = 0 → constantCoeff (c • f) = 0 := fun c f hf => by
    rw [show c • f = MvPowerSeries.C c * f from (MvPowerSeries.smul_eq_C_mul f c), map_mul, hf, mul_zero]
  have zE : constantCoeff (c1 + c2 - c0) = 0 := by rw [map_sub, map_add, zc1, zc2, zc0]; simp
  rw [UU_eq _ _ (triple_sum_constantCoeff _), UU_eq _ _ (z0p3 1), UU_eq _ _ (z0p3 2), QQ_eq, hph2, ← hc0, ← hc1, ← hc2, ← ha,
    ← hb1, ← hb2, ← ex_nsmul _ zE V.l,
    ← ex_add _ _ (by rw [map_sub, za, zs _ _ zc0, sub_zero]) (by rw [map_sub, map_add, zb1, zb2, za]; simp),
    ← ex_add _ _ (by rw [map_sub, zb1, zs _ _ zc1, sub_zero]) (by rw [map_sub, zb2, zs _ _ zc2, sub_zero]),
    ← ex_add _ _ (by rw [map_add, map_sub, map_sub, zb1, zb2, zs _ _ zc1, zs _ _ zc2]; simp)
      (by rw [map_nsmul, zE, nsmul_zero])]
  congr 1
  rw [Nat.cast_smul_eq_nsmul C, Nat.cast_smul_eq_nsmul C, Nat.cast_smul_eq_nsmul C]
  simp only [nsmul_sub, nsmul_add]
  abel
end Formalism.L2.FormalSeriesBounds.FunEq
