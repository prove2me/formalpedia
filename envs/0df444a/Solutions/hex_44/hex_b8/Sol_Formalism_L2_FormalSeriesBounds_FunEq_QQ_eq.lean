-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.FunEq.QQ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:41:44.742365+00:00
-- url     : https://prove2.me/submissions/5a70c789-437e-48fe-9747-de6e6c3642d3

import Definitions.hex_f5.hex_f4.Def_Formalism_LocalToGlobal_CharacterGerms_IndexRaiseFirst
import Definitions.hex_29.hex_20.Def_Formalism_LocalToGlobal_CharacterGerms_TripleMultiplicationConstantCoeff
import Theorems.hex_f3.hex_8e.Thm_Formalism_L2_FormalSeriesBounds_FunEq_z0p3
import Theorems.hex_e7.hex_4f.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_sum_constantCoeff
import Theorems.hex_b7.hex_4a.Thm_Formalism_L2_FormalSeriesBounds_FunEq_triple_multiplication_constantCoeff
import Theorems.hex_62.hex_80.Thm_Formalism_L2_FormalSeriesBounds_FunEq_constant_zero_two_points
import Theorems.hex_be.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_FunEq_hph2
import Theorems.hex_9d.hex_bd.Thm_Formalism_L2_FormalSeriesBounds_FunEq_eval_height_constantCoeff
import Theorems.hex_af.hex_06.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ev_ex
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_59.hex_fb.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pp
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
theorem _root_.solution (Y : FBChart C V O dd) : QQ Y = ex (ev (n := 3) ![m3 Y.B.G V.l, p3 1] Y.h +
    ev (n := 3) ![m3 Y.B.G V.l, p3 2] Y.h - ev (n := 3) ![m3 Y.B.G V.l, SS Y.B.G] Y.h) := by
  have ha : Z0 (![m3 Y.B.G V.l, p3 1, p3 2] : Fin 3 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact triple_multiplication_constantCoeff _ _ j
    · exact z0p3 1 j
    · exact z0p3 2 j
  have hE0 : constantCoeff (ev (n := 3) ![p3 0, p3 1] Y.h + ev (n := 3) ![p3 0, p3 2] Y.h -
      ev (n := 3) ![p3 0, SS Y.B.G] Y.h) = 0 := by
    rw [map_sub, map_add, eval_height_constantCoeff Y (z0p3 0) (z0p3 1), eval_height_constantCoeff Y (z0p3 0) (z0p3 2), eval_height_constantCoeff Y (z0p3 0) (triple_sum_constantCoeff _)]
    simp
  unfold QQ
  rw [hph2, ev_ex ha _ hE0, ev_sub ha, ev_add ha, ev_ev (constant_zero_two_points _ (z0p3 0) (z0p3 1)) ha,
    ev_ev (constant_zero_two_points _ (z0p3 0) (z0p3 2)) ha, ev_ev (constant_zero_two_points _ (z0p3 0) (triple_sum_constantCoeff _)) ha]
  have e1 : (fun k j => ev ![m3 Y.B.G V.l, p3 1, p3 2] ((![p3 0, p3 1] : Fin 2 → Pt C 3 dd) k j)) =
      ![m3 Y.B.G V.l, p3 1] := by
    funext k j; fin_cases k
    · exact ev_X ha 0 j
    · exact ev_X ha 1 j
  have e2 : (fun k j => ev ![m3 Y.B.G V.l, p3 1, p3 2] ((![p3 0, p3 2] : Fin 2 → Pt C 3 dd) k j)) =
      ![m3 Y.B.G V.l, p3 2] := by
    funext k j; fin_cases k
    · exact ev_X ha 0 j
    · exact ev_X ha 2 j
  have e3 : (fun k j => ev ![m3 Y.B.G V.l, p3 1, p3 2] ((![p3 0, SS Y.B.G] : Fin 2 → Pt C 3 dd) k j)) =
      ![m3 Y.B.G V.l, SS Y.B.G] := by
    funext k j; fin_cases k
    · exact ev_X ha 0 j
    · show ev ![m3 Y.B.G V.l, p3 1, p3 2] (ev (n := 3) ![p3 1, p3 2] (Y.B.G.F j)) = SS Y.B.G j
      rw [ev_ev (z0_pp 1 2) ha]
      congr 1
      funext k' m; fin_cases k'
      · exact ev_X ha 1 m
      · exact ev_X ha 2 m
  rw [e1, e2, e3]
end Formalism.L2.FormalSeriesBounds.FunEq
