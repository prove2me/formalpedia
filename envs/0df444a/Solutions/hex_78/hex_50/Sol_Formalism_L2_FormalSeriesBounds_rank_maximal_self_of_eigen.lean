-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.rank_maximal_self_of_eigen
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:43:25.217296+00:00
-- url     : https://prove2.me/submissions/f16ddde7-d577-4eb4-aec9-f8ff1e60339a

import Definitions.hex_3c.hex_6d.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfCore
import Definitions.hex_1c.hex_3f.Def_Formalism_LocalToGlobal_CharacterGerms_MmOfUnitMul
import Definitions.hex_ba.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePProjLieSelf
import Definitions.hex_9a.hex_dc.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalSelfOfProjection
import Theorems.hex_37.hex_35.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawCol_sg
import Theorems.hex_8c.hex_95.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_sg
import Theorems.hex_a3.hex_0f.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_constant_zero_multiplication_triple
import Theorems.hex_af.hex_06.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ev_ex
import Theorems.hex_18.hex_0c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_add
import Theorems.hex_69.hex_da.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_sum
import Theorems.hex_fd.hex_10.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_zero
import Theorems.hex_f4.hex_7e.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_constantCoeff
import Theorems.hex_3b.hex_13.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_integral
import Theorems.hex_ed.hex_14.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_height_multiple_constantCoeff
import Theorems.hex_9c.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_intS_of_mul_eq_one
import Theorems.hex_f2.hex_7c.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_multiplication_constantCoeff_zero
import Theorems.hex_0c.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_sum_height_telescope
import Theorems.hex_99.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_l_mul
import Theorems.hex_2d.hex_0d.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_sub
import Theorems.hex_91.hex_9d.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_FK_self
import Theorems.hex_28.hex_e1.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_const_ev
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_3f.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_add
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_4c.hex_cf.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_sub
import Theorems.hex_56.hex_26.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_eval_points_two
import Theorems.hex_af.hex_44.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_h_const
import Theorems.hex_70.hex_df.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_mul
import Theorems.hex_6f.hex_12.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_one
import Theorems.hex_67.hex_49.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_toK_self
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_a0.hex_cb.Thm_Formalism_L2_FormalSeriesBounds_RowTiePLSmall_lSmall_holds
import Theorems.hex_e6.hex_19.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_pow_cong
import Theorems.hex_f1.hex_b9.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_star_rel
import Theorems.hex_f6.hex_b8.Thm_Formalism_L2_FormalSeriesBounds_RowTiePProj_tends_pow_one
import Theorems.hex_0c.hex_fa.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_aLin_single
import Theorems.hex_32.hex_35.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_coeff_aOf_smul
import Theorems.hex_18.hex_52.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_first_vanishing_of_unit_smul
import Theorems.hex_76.hex_91.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_linAct_comb
import Theorems.hex_20.hex_22.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_mm_of_unit_mul
import Theorems.hex_bb.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_not_mm_one
import Theorems.hex_84.hex_82.Thm_Formalism_L2_FormalSeriesBounds_SelfAdjointTop_tyS_coeff_l
import Theorems.hex_ed.hex_03.Thm_Formalism_L2_FormalSeriesBounds_SelfData_gm_int
import Theorems.hex_28.hex_32.Thm_Formalism_L2_FormalSeriesBounds_SelfData_gm_pair
import Theorems.hex_c5.hex_12.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_aLin_mul_left
import Theorems.hex_fb.hex_70.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_aLin_mul_right
import Theorems.hex_71.hex_c4.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_aLin_sum_right
import Theorems.hex_74.hex_56.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_actCv_const
import Theorems.hex_20.hex_9a.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_adj_seq
import Theorems.hex_ef.hex_21.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_gm_frob
import Theorems.hex_4d.hex_72.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_linAct_int
import Theorems.hex_67.hex_63.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_linAct_of_lim
import Theorems.hex_70.hex_ce.Thm_Formalism_L2_FormalSeriesBounds_SelfLinear_mm_of_unit_mul
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_66.hex_df.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_pow
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_11.hex_31.Thm_Formalism_L2_FormalSeriesBounds_agr_of_ty
import Theorems.hex_08.hex_87.Thm_Formalism_L2_FormalSeriesBounds_coeff1_of_lgLin
import Theorems.hex_d2.hex_1f.Thm_Formalism_L2_FormalSeriesBounds_first_step_second_half
import Theorems.hex_4f.hex_b4.Thm_Formalism_L2_FormalSeriesBounds_hom_of_lgLin
import Theorems.hex_3c.hex_3f.Thm_Formalism_L2_FormalSeriesBounds_intS_aOf
import Theorems.hex_d4.hex_90.Thm_Formalism_L2_FormalSeriesBounds_intS_c2lin
import Theorems.hex_bc.hex_be.Thm_Formalism_L2_FormalSeriesBounds_mm_add
import Theorems.hex_a6.hex_b0.Thm_Formalism_L2_FormalSeriesBounds_mm_mul_ge
import Theorems.hex_e1.hex_9b.Thm_Formalism_L2_FormalSeriesBounds_mm_sum
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_62.hex_32.Thm_Formalism_L2_FormalSeriesBounds_projLieSelf_of
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_subst_inCol
import Theorems.hex_80.hex_3f.Thm_P2M_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mm_mul_ge__92a579d41512
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
theorem double_multiplication_succ (G : FGLaw C dd) (n : ℕ) (i : Fin dd) :
    mm2 G (n + 1) i = ev ![mm2 G n, pt C (n := 2) dd 0] (G.F i) := by
  have h1 : Z0 (![pt C (n := 2) dd 0] : Fin 1 → Pt C 2 dd) := fun k j => by fin_cases k; exact z0_pt 0 j
  have h2 : Z0 (![mulL G.F n, pt C dd 0] : Fin 2 → Pt C 1 dd) := fun k j => by
    fin_cases k
    · exact multiplication_constantCoeff_zero G n j
    · exact z0_pt 0 j
  show ev ![pt C (n := 2) dd 0] (ev ![mulL G.F n, pt C dd 0] (G.F i)) = _
  rw [ev_ev h2 h1]
  congr 1
  funext k j
  fin_cases k
  · rfl
  · exact ev_X h1 0 j
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem first_partial_unit_eq_exp (Y : FBChart C V O dd) (n : ℕ) : p1 Y n = ex (gg Y n + Y.h - gg Y (n + 1)) := by
  have hph : Y.B.ph1 = ex (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) := by
    have := Y.gauge.ph1
    rwa [toK_self, FK_self] at this
  have h3 := constant_zero_multiplication_triple Y n
  have hA : Z0 (![pt C (n := 3) dd 0, pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 0 j
    · exact z0_pt 2 j
  have hB : Z0 (![pt C (n := 3) dd 1, pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 1 j
    · exact z0_pt 2 j
  have hPP : Z0 (![pt C (n := 3) dd 0, pt C dd 1] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact z0_pt 0 j
    · exact z0_pt 1 j
  have hadd : ∀ j, constantCoeff (addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1) j) = 0 := fun j =>
    const_ev hPP (Y.B.G.const j)
  have hC : Z0 (![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) := fun k j => by
    fin_cases k
    · exact hadd j
    · exact z0_pt 2 j
  have hE0 : constantCoeff (ev (n := 3) ![pt C dd 0, pt C dd 2] Y.h + ev (n := 3) ![pt C dd 1, pt C dd 2] Y.h -
      ev (n := 3) ![addOf Y.B.G.F (pt C dd 0) (pt C dd 1), pt C dd 2] Y.h) = 0 := by
    rw [map_sub, map_add, const_ev hA (h_const Y), const_ev hB (h_const Y), const_ev hC (h_const Y)]
    simp
  unfold p1
  rw [hph, ev_ex h3 _ hE0, ev_sub h3, ev_add h3, ev_ev hA h3, ev_ev hB h3, ev_ev hC h3]
  congr 1
  have eA : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![pt C (n := 3) dd 0, pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) = ![mm2 Y.B.G n, pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · exact ev_X h3 0 i
    · exact ev_X h3 2 i
  have eB : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![pt C (n := 3) dd 1, pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) = ![pt C (n := 2) dd 0, pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · exact ev_X h3 1 i
    · exact ev_X h3 2 i
  have eC : (fun k i => ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
      ((![addOf Y.B.G.F (pt C (n := 3) dd 0) (pt C dd 1), pt C dd 2] : Fin 2 → Pt C 3 dd) k i)) =
      ![mm2 Y.B.G (n + 1), pt C (n := 2) dd 1] := by
    funext k i
    fin_cases k
    · show ev ![mm2 Y.B.G n, pt C (n := 2) dd 0, pt C (n := 2) dd 1]
          (ev ![pt C (n := 3) dd 0, pt C dd 1] (Y.B.G.F i)) = mm2 Y.B.G (n + 1) i
      rw [ev_ev hPP h3, double_multiplication_succ]
      congr 1
      funext k' j
      fin_cases k'
      · exact ev_X h3 0 j
      · exact ev_X h3 1 j
    · exact ev_X h3 2 i
  rw [eA, eB, eC, PartialDerivEval.eval_points_two]
  rfl
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]
theorem second_coord_mul_inner (Y : FBChart C V O dd) : Y.u1 * ∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1) = 1 := by
  have hl : 1 ≤ V.l := V.l_prime.one_lt.le
  have hu : Y.u1 = ex (gg Y V.l - (V.l : C) • Y.h) := rfl
  have hE : ∀ i, constantCoeff (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1)) = 0 := fun i => by
    rw [map_sub, map_add, height_multiple_constantCoeff, height_multiple_constantCoeff, h_const]; simp
  have hprod : ∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1) =
      ex (∑ i ∈ Finset.range (V.l - 1), (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1))) := by
    rw [ex_sum _ _ hE]
    exact Finset.prod_congr rfl fun i _ => first_partial_unit_eq_exp Y (i + 1)
  have hU0 : constantCoeff (gg Y V.l - (V.l : C) • Y.h) = 0 := by
    rw [map_sub, height_multiple_constantCoeff, show (V.l : C) • Y.h = ((V.l : ℕ) : PS C 2 dd) * Y.h by
      rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul], map_mul, h_const, mul_zero, sub_zero]
  have hS0 : constantCoeff (∑ i ∈ Finset.range (V.l - 1), (gg Y (i + 1) + Y.h - gg Y (i + 1 + 1))) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hE i
  rw [hu, hprod, ← ex_add _ _ hU0 hS0, sum_height_telescope Y V.l hl]
  have key : ∀ (A B : PS C 2 dd) (L : ℕ), 1 ≤ L → A - L • B + (B - A + (L - 1) • B) = 0 := by
    intro A B L hL
    obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
    rw [Nat.add_sub_cancel, succ_nsmul]
    abel
  have e : gg Y V.l - (V.l : C) • Y.h + (Y.h - gg Y V.l + (V.l - 1) • Y.h) = 0 := by
    rw [Nat.cast_smul_eq_nsmul C]
    exact key _ _ _ hl
  rw [e, ex_zero]
end Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open FirstUnitSeriesIntegrality
theorem first_unit_series_integral : FirstUnitSeriesIntegral := by
  intro C _ _ V O _ _ dd Y
  have hP : IntS V (∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1)) :=
    Finset.prod_induction _ (IntS V) (fun a b ha hb => PartialDerivEval.intS_mul ha hb) PartialDerivEval.intS_one
      fun i _ => first_partial_unit_integral Y (i + 1)
  have hP0 : MvPowerSeries.constantCoeff (∏ i ∈ Finset.range (V.l - 1), p1 Y (i + 1)) = 1 := by
    rw [map_prod]; exact Finset.prod_eq_one fun i _ => first_partial_unit_constantCoeff Y (i + 1)
  exact intS_of_mul_eq_one (by rw [mul_comm]; exact second_coord_mul_inner Y) hP0 hP
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
theorem aLin_int (Y : FBChart C V O dd) {u v : Fin dd → C} (hu : ∀ i, V.Ge 0 (u i)) (hv : ∀ i, V.Ge 0 (v i)) :
    V.Ge 0 (Y.aLin u v) :=
  VF.Ge.sum fun j _ => (hv j).mul_int (intS_aOf Y (first_unit_series_integral C V O dd Y) u hu _)
end SelfLinear
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
section Self2
variable {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0]
theorem onType (Y : FBChart C V O dd) (p : SelfData Y d I0) (g : Fin 2) (a0 : ZMod d) (u0 : Fin dd → C)
    (hu0 : ∀ i, V.Ge 0 (u0 i)) (q : I0) (hq : a0 + 1 = p.ty0 q + p.hd)
    (hc0 : V.MM (∑ col, Y.aLin (fun i => p.gm a0 col g * u0 i) (fun i => p.gm (p.ty0 q) col (1 - g) * p.e q i))) :
    V.MM (Y.aLin u0 (p.e q)) := by
  have hty : p.ty0 q = a0 + 1 + p.hd := by
    rw [hq, add_assoc, p.hd_two, add_zero]
  have hL := aLin_int Y hu0 (p.e_int q)
  have e1 : ∑ col, Y.aLin (fun i => p.gm a0 col g * u0 i) (fun i => p.gm (p.ty0 q) col (1 - g) * p.e q i) =
      (∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) * Y.aLin u0 (p.e q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [aLin_mul_left, aLin_mul_right, hty]
    ring
  rw [e1] at hc0
  have hS : V.MM (1 - ∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) := by
    rw [← SelfData.gm_pair Y p (a0 + 1) g, ← Finset.sum_sub_distrib]
    refine mm_sum _ _ fun col _ => ?_
    rw [← sub_mul]
    exact mm_mul_ge (gm_frob Y p a0 col g) (SelfData.gm_int Y p _ _ _)
  have e2 : Y.aLin u0 (p.e q) =
      (1 - ∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) * Y.aLin u0 (p.e q) +
        (∑ col, p.gm a0 col g ^ V.l * p.gm (a0 + 1 + p.hd) col (1 - g)) * Y.aLin u0 (p.e q) := by ring
  rw [e2]
  exact mm_add (mm_mul_ge hS hL) hc0
end Self2
end SelfLinear
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePE0
section Seq
variable {C : Type} [Field C] {V : VF C}
end Seq
end RowTiePE0
end Formalism.L2.FormalSeriesBounds
end
end
section
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace Formalism.L2.FormalSeriesBounds
namespace RowTiePE0
section Seq
variable {C : Type} [Field C] {V : VF C}
end Seq
end RowTiePE0
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
namespace SelfLinear
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
section Self2
variable {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0]
theorem orth (hAdj : ALinAdjSt) (Y : FBChart C V O dd) (p : SelfData Y d I0) (a0 : ZMod d) (u0 : Fin dd → C)
    (hu0 : ∀ i, V.Ge 0 (u0 i)) (heig : ∀ β, linAct (Y.B.A.act β) u0 = p.em a0 β • u0) (hV1 : Y.FirstVanishingAt u0)
    (q : I0) (hq : a0 + 1 ≠ p.ty0 q + p.hd) : V.MM (Y.aLin u0 (p.e q)) := by
  obtain ⟨β, hβ⟩ := p.em_sep (a0 + 1) (p.ty0 q + p.hd) hq
  obtain ⟨e, eb, he, heb, -, hadj⟩ := adj_seq hAdj Y (fun _ => β) (actCv_const Y β) (actCv_const Y (star β))
  have e1 : linAct e u0 = p.em a0 β • u0 := linAct_of_lim Y he (fun _ => heig β) (tends_const _)
  have e2 : linAct eb (p.e q) = p.em (p.ty0 q + p.hd) β • p.e q :=
    linAct_of_lim Y (s := fun _ => star β) heb (fun _ => by rw [p.e_eig, p.em_conj]) (tends_const _)
  have h := hadj u0 hu0 hV1 (p.e q) (p.e_int q)
  rw [e1, e2] at h
  have f1 : Y.aLin (p.em a0 β • u0) (p.e q) = p.em a0 β ^ V.l * Y.aLin u0 (p.e q) :=
    aLin_mul_left Y (p.em a0 β) u0 (p.e q)
  have f2 : Y.aLin u0 (p.em (p.ty0 q + p.hd) β • p.e q) = p.em (p.ty0 q + p.hd) β * Y.aLin u0 (p.e q) :=
    aLin_mul_right Y _ u0 (p.e q)
  rw [f1, f2] at h
  have hL := aLin_int Y hu0 (p.e_int q)
  refine mm_of_unit_mul hβ ?_
  have e3 : (p.em (a0 + 1) β - p.em (p.ty0 q + p.hd) β) * Y.aLin u0 (p.e q) =
      (p.em (a0 + 1) β - p.em a0 β ^ V.l) * Y.aLin u0 (p.e q) +
        (p.em a0 β ^ V.l * Y.aLin u0 (p.e q) - p.em (p.ty0 q + p.hd) β * Y.aLin u0 (p.e q)) := by ring
  rw [e3]
  exact mm_add (mm_mul_ge (p.em_frob a0 β) hL) h
end Self2
end SelfLinear
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MaximalIdealCongruence RowTiePE0 RowTiePProj RowTiePLSmall SelfLinear
theorem noLin_self (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) {C : Type} [Field C] [CharZero C] {V : VF C}
    {O : Type} [CommRing O] [StarRing O] {dd : ℕ} (Y : FBChart C V O dd) {d : ℕ} [NeZero d] {I0 : Type} [Fintype I0]
    (p : SelfData Y d I0) (g : Fin 2) (a0 : ZMod d) (u0 : Fin dd → C) (hu0 : ∀ i, V.Ge 0 (u0 i))
    (heig : ∀ β, linAct (Y.B.A.act β) u0 = p.em a0 β • u0) (hV1 : Y.FirstVanishingAt u0)
    (hc0 : ∀ q : I0, V.MM (∑ col, Y.aLin (fun i => p.gm a0 col g * u0 i)
      (fun i => p.gm (p.ty0 q) col (1 - g) * p.e q i))) :
    ∀ v : Fin dd → C, (∀ i, V.Ge 0 (v i)) → V.MM (Y.aLin u0 v) := by
  intro v hv
  have hq : ∀ q, V.MM (Y.aLin u0 (p.e q)) := fun q => by
    by_cases h : a0 + 1 = p.ty0 q + p.hd
    · exact onType Y p g a0 u0 hu0 q h (hc0 q)
    · exact orth hAdj Y p a0 u0 hu0 heig hV1 q h
  obtain ⟨ε, hε, hε1, hεx⟩ := p.em_unr
  have hl2 : 2 ≤ V.l := V.l_prime.two_le
  have hεs := star_rel hε
  have hεs1 : ∀ a, V.MM (p.em a (star ε) - 1) := fun a => by rw [p.em_conj]; exact hε1 _
  have hεsx : ∀ x : O, (∀ a, V.MM (p.em a x)) → ∃ y, star ε * x = (V.l : O) * y := by
    intro x hx
    obtain ⟨y, hy⟩ := hεx (star x) fun a => by rw [p.em_conj]; exact hx _
    refine ⟨star y, ?_⟩
    have h := congrArg star hy
    simp only [star_mul, star_star, star_natCast] at h
    rw [mul_comm, h, mul_comm]
  have cvA : ActCv Y (fun n => ε ^ V.l ^ n) := fun N i μ => by
    obtain ⟨n0, h⟩ := lSmall_holds C V O dd Y (fun n => ε ^ V.l ^ (n + 1)) (fun n => ε ^ V.l ^ n)
      (pow_cong hl2 hε) N i μ
    exact ⟨n0, h⟩
  have cvB : ActCv Y (fun n => star ε ^ V.l ^ n) := fun N i μ => by
    obtain ⟨n0, h⟩ := lSmall_holds C V O dd Y (fun n => star ε ^ V.l ^ (n + 1)) (fun n => star ε ^ V.l ^ n)
      (pow_cong hl2 hεs) N i μ
    exact ⟨n0, h⟩
  have sA : (fun n => star (ε ^ V.l ^ n)) = fun n => star ε ^ V.l ^ n := funext fun n => star_pow _ _
  obtain ⟨e, eb, he, heb, hib, hadj⟩ := adj_seq hAdj Y (fun n => ε ^ V.l ^ n) cvA (by rw [sA]; exact cvB)
  simp only [star_pow] at heb
  have e1 : linAct e u0 = (1 : C) • u0 :=
    linAct_of_lim Y he (χ := fun n => p.em a0 ε ^ V.l ^ n) (fun n => by rw [heig, map_pow]) (tends_pow_one (hε1 a0))
  rw [one_smul] at e1
  obtain ⟨b, hb⟩ := hPL C V O dd Y d I0 p (star ε) hεs hεs1 hεsx eb heb v
  obtain ⟨wd, hwd, hsat⟩ := p.e_sat
  have hbint : ∀ c, V.Ge 0 (b c) := by
    intro c
    have e : b c = ∑ x, linAct eb v x * wd x c := by
      rw [hb]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ c', ∑ x, b c' * p.e c' x * wd x c = b c' * (if c' = c then 1 else 0) := by
        intro c'
        rw [← hsat c' c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    exact VF.Ge.sum fun x _ => (linAct_int hib hv x).mul_int (hwd x c)
  have h := hadj u0 hu0 hV1 v hv
  rw [e1, hb, aLin_sum_right] at h
  have e2 : Y.aLin u0 v = (Y.aLin u0 v - ∑ c, b c * Y.aLin u0 (p.e c)) + ∑ c, b c * Y.aLin u0 (p.e c) := by ring
  rw [e2]
  exact mm_add h (mm_sum _ _ fun c _ => mm_mul_ge' (hbint c) (hq c))
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
namespace Formalism.L2.FormalSeriesBounds
theorem noLinSelf_of (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) : NoLinSelfSt :=
  fun _ _ _ _ _ _ _ _ Y _ _ _ _ p g a0 u0 hu0 heig hV1 hc0 => noLin_self hAdj hPL Y p g a0 u0 hu0 heig hV1 hc0
end Formalism.L2.FormalSeriesBounds
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
section Wit
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
theorem RawChart.mem_tySet_iff (X : RawChart C d I κ) (V : VF C) (g : Fin 2) (x : ℕ → I g ⊕ JJ I g → C) :
    x ∈ X.TySet V g ↔ ∃ γ lam, X.TyWit V g x γ lam := Iff.rfl
end Wit
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open SelfAdjointTop MaximalIdealCongruence
theorem rank_maximal_self_core (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hNL : NoLinSelfSt) :
    RankMaximalSelfOfNondegenerate := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p hN hrk Hc hAlt g a hbig w x hG hc0 c
  by_contra hwc
  have hl := V.l_prime.two_le
  obtain ⟨γ, lam, hγ, hlam, hlg, hfil⟩ := ((Y.rawSelf p).mem_tySet_iff V g x).1 hG.1.1
  have h0 : x 0 = Sum.elim w 0 := hG.1.2.1
  have h1 : ∀ c, x 1 (Sum.inl c) = 0 := hG.2
  have hγ0 : ∀ s, MvPowerSeries.constantCoeff (γ s) = 0 := fun s => (hγ s).1

  obtain ⟨a0, ha0⟩ : ∃ a0 : ZMod d, ∀ c : I0, w c ≠ 0 → p.ty0 c = a0 := by
    refine ⟨if g = 0 then a else a + p.hd, fun c' hw => ?_⟩
    by_contra hne
    apply hw
    have h2 := hG.1.2.2 0 (Sum.inl c') (by
      show (if g = 0 then p.ty0 c' else p.ty0 c' + p.hd) ≠ a + ((0 : ℕ) : ZMod d)
      rw [Nat.cast_zero, add_zero]
      by_cases hg : g = 0
      · rw [if_pos hg] at hne ⊢
        exact hne
      · rw [if_neg hg] at hne ⊢
        intro h3
        apply hne
        rw [← h3, add_assoc, p.hd_two, add_zero])
    rw [h0] at h2
    exact h2
  have hwI : ∀ c : I0, V.Ge 0 (w c) := fun c' => by
    have h2 := (Hc g).t2 x hG.1.1 0 (fun i hi => absurd hi (Nat.not_lt_zero _)) (Sum.inl c')
    rw [h0] at h2
    exact h2
  let u0 : Fin dd → C := fun i => ∑ c : I0, w c * p.e c i
  let U : Fin 2 → Fin dd → C := fun col i => p.gm a0 col g * u0 i
  let γc : Fin 2 → Fin dd → PowerSeries C := fun col i => γ (col, i)
  have hu0I : ∀ i, V.Ge 0 (u0 i) := fun i => VF.Ge.sum fun c' _ => VF.Ge.mul_int (hwI c') (p.e_int c' i)
  have hgI : ∀ b r s, V.Ge 0 (p.gm b r s) := fun b r s => SelfData.gm_int Y p b r s
  have hUI : ∀ col i, V.Ge 0 (U col i) := fun col i => VF.Ge.mul_int (hgI _ _ _) (hu0I i)
  have hU : ∀ col i, ∑ c : I0, (Y.rawSelf p).u g c (col, i) * w c = U col i := by
    intro col i
    show ∑ c : I0, (p.gm (p.ty0 c) col g * p.e c i) * w c = p.gm a0 col g * ∑ c : I0, w c * p.e c i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases hw : w c' = 0
    · rw [hw]; ring
    · rw [ha0 c' hw]; ring
  have hcv : ∀ col, IsCv V (γc col) := fun col i => hγ (col, i)
  have hcol : ∀ (col : Fin 2) (f : MvPowerSeries (Fin dd) C), alongCv γ (inCol col f) = alongCv (γc col) f :=
    fun col f => subst_inCol hγ0 col f
  have hLg : ∀ col, Y.LgLin (γc col) (U col) := by
    intro col i
    have h2 : alongCv (γc col) (un1 (Y.lg i)) =
        ∑ c : I0, (Y.rawSelf p).u g c (col, i) • tyS V.l (fun s => x s (Sum.inl c)) := by
      rw [← hcol]
      exact hlg (col, i)
    rw [h2, ← hU]
    exact agr_of_ty (I := fun _ => I0) h0 h1 _

  obtain ⟨col, hcolU⟩ : ∃ col, ¬ V.MM (p.gm a0 col g) := by
    by_contra hall
    push Not at hall
    apply not_mm_one (V := V)
    rw [← SelfData.gm_pair Y p a0 g]
    exact mm_sum _ _ fun r _ => mm_mul_ge (hall r) (hgI _ _ _)
  have hV1U : ∀ r, Y.FirstVanishingAt (U r) := fun r => hV1 C V O dd Y (γc r) (U r) (hcv r) (hLg r)
  have hV1u : Y.FirstVanishingAt u0 := first_vanishing_of_unit_smul Y hcolU (hgI _ _ _) (hV1U col)
  have heig : ∀ β, linAct (Y.B.A.act β) u0 = p.em a0 β • u0 := by
    intro β
    show linAct (Y.B.A.act β) (fun i => ∑ c : I0, w c * p.e c i) = _
    rw [linAct_comb]
    funext i
    show ∑ c : I0, w c * linAct (Y.B.A.act β) (p.e c) i = p.em a0 β * ∑ c : I0, w c * p.e c i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [p.e_eig]
    show w c' * (p.em (p.ty0 c') β * p.e c' i) = _
    by_cases hw : w c' = 0
    · rw [hw]; ring
    · rw [ha0 c' hw]; ring

  have hlink : ∀ q : I0, V.MM (∑ r, Y.aLin (U r) (fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)) := by
    intro q
    have hq := congrArg (PowerSeries.coeff V.l) (hfil q)
    rw [tyS_coeff_l hl, map_add, map_sub, map_sum] at hq
    have hz : ∑ c : I0, PowerSeries.coeff V.l (if (Y.rawSelf p).ty g c = (Y.rawSelf p).ty (1 - g) q then
        (Y.rawSelf p).sg1 ((Y.rawSelf p).u g c) ((Y.rawSelf p).u (1 - g) q) • tyS V.l (fun s => x s (Sum.inl c))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun c' _ => ?_
      split_ifs
      · rw [map_smul, tyS_coeff_l hl, h1 c', smul_zero]
      · rw [map_zero]
    rw [hz, add_zero] at hq
    have hsg : alongCv γ ((Y.rawSelf p).sg ((Y.rawSelf p).u (1 - g) q)) =
        ∑ r, alongCv (γc r) (un1 (Y.sgP fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)) := by
      rw [Y.rawSelf_sg p, Fin.sum_univ_two, Fin.sum_univ_two, ← hcol, ← hcol, Y.rawCol_sg, Y.rawCol_sg]
      exact MvPowerSeries.subst_add (MvPowerSeries.hasSubst_of_constantCoeff_zero hγ0) _ _
    rw [hsg, map_sum] at hq
    have hc := hc0 q
    have hc' : V.MM ((V.l : C) * x 1 (Sum.inr q)) := hc
    rw [hq] at hc'
    have hvI : ∀ r i, V.Ge 0 (p.gm (p.ty0 q) r (1 - g) * p.e q i) :=
      fun r i => VF.Ge.mul_int (hgI _ _ _) (p.e_int q i)
    have hL := fun r => hC0 C V O dd Y (γc r) (U r) (hcv r) (hLg r) _ (hvI r)
    have e : ∑ r, Y.aLin (U r) (fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i) =
        (V.l : C) * PowerSeries.coeff V.l (lam q) -
          (V.l : C) * (PowerSeries.coeff V.l (lam q) -
            ∑ r, PowerSeries.coeff V.l (alongCv (γc r) (un1 (Y.sgP fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)))) -
          ∑ r, ((V.l : C) * PowerSeries.coeff V.l
            (alongCv (γc r) (un1 (Y.sgP fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i))) -
              Y.aLin (U r) (fun i => p.gm (p.ty0 q) r (1 - g) * p.e q i)) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      ring
    rw [e]
    exact mm_sub (mm_sub (mm_l_mul ((hlam q).2 _)) hc') (mm_sum _ _ fun r _ => hL r)
  have hnl := hNL C V O dd Y d I0 p g a0 u0 hu0I heig hV1u hlink

  have hfun : (fun i => PowerSeries.coeff 1 (γc col i)) = U col :=
    funext fun i => coeff1_of_lgLin Y (hcv col) (hLg col) i
  obtain ⟨b, hb, hbc⟩ := first_step_second_half C V Y.algClosed dd Y.B.G Y.intF (Y.aOf (U col)) (Y.chartLinearTerm (U col))
    (intS_aOf Y (first_unit_series_integral C V O dd Y) _ (hUI col)) (intS_c2lin Y _ (hUI col))
    (fun j => by
      rw [coeff_aOf_smul Y (p.gm a0 col g) u0, ← aLin_single]
      refine mm_mul_ge' ((hgI _ _ _).pow _) (hnl _ fun i => ?_)
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same]; exact VF.Ge.one
      · rw [Pi.single_eq_of_ne hij]; exact VF.Ge.zero 0)
    (hFE C V O dd Y (U col) (hUI col) (hV1U col))
  refine hN (γc col) (hcv col) ?_ ?_ ⟨b, hb, ?_⟩
  · by_contra hall
    push Not at hall
    apply hwc
    have hall' : ∀ i, V.MM (U col i) := fun i => by rw [← congrFun hfun i]; exact hall i
    have hu0M : ∀ i, V.MM (u0 i) := fun i => mm_of_unit_mul hcolU (hgI _ _ _) (hall' i)
    obtain ⟨wd, hwd, hsat⟩ := p.e_sat
    have e : w c = ∑ i, u0 i * wd i c := by
      show w c = ∑ i, (∑ c' : I0, w c' * p.e c' i) * wd i c
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ c' : I0, ∑ i, w c' * p.e c' i * wd i c = w c' * (if c' = c then 1 else 0) := by
        intro c'
        rw [← hsat c' c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e]
    exact mm_sum _ _ fun i _ => mm_mul_ge (hu0M i) (hwd i c)
  · intro i μ hμ0 hμ1
    rw [hom_of_lgLin Y (hcv col) (hLg col) i μ hμ0 hμ1]
    exact mm_zero
  · rw [hfun]
    exact hbc
end Formalism.L2.FormalSeriesBounds
end
end
section
set_option autoImplicit false
namespace Formalism.L2.FormalSeriesBounds
theorem rank_maximal_self_of_projection (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hAdj : ALinAdjSt) (hPL : ProjLieSelfSt) :
    RankMaximalSelfOfNondegenerate :=
  rank_maximal_self_core hV1 hFE hC0 (noLinSelf_of hAdj hPL)
end Formalism.L2.FormalSeriesBounds
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
theorem solution (hV1 : FirstVanishingCore) (hFE : FunEqCoreSt) (hC0 : CurveLinearTermCondition) (hAdj : ALinAdjSt)
    (hE : RowTiePKey.KeyEigSt) : RankMaximalSelfOfNondegenerate := by
  exact rank_maximal_self_of_projection hV1 hFE hC0 hAdj (projLieSelf_of hE)
