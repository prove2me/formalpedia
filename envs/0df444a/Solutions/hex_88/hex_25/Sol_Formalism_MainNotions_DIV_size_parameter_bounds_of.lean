-- Prove2me | solution 1 for Formalism.MainNotions.DIV.size_parameter_bounds_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:36.674335+00:00
-- url     : https://prove2.me/submissions/a629e687-5e7c-40d0-8ada-4c71bff4c0b1

import Mathlib
import Definitions.hex_d5.hex_36.Def_Formalism_SharpRestriction_Divisibility_FlipOneTwo
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Definitions.hex_b1.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_StatementFamilies_ArithmeticCylinders
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_fa.hex_c2.Def_Formalism_SharpRestriction_Divisibility_IntegralModelsLocalData
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_81.hex_71.Def_Formalism_GelfandTransference_HadamardGelfand_Transference
import Definitions.hex_28.hex_80.Def_Formalism_SharpRestriction_Divisibility_AdmissibleRank_LogDiscriminantLeSquareSizeFamily
import Theorems.hex_c7.hex_31.Thm_Formalism_BasicNotions_ParamsT_Cp_nonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_34.hex_d8.Thm_Formalism_MainNotions_placeRankTwoOne_TT_le_nat
import Theorems.hex_d5.hex_59.Thm_Formalism_MainNotions_placeRankTwoOne_TT_nonneg
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
namespace Formalism.MainNotions.DIV
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : ParamsT D L P) (CP AP : ℝ)
    (h0 : 0 ≤ placeRankTwoOne.PP D L CP AP) (hPP : placeRankTwoOne.PP D L CP AP ≤ T.PP) (hCb : L.Ct ≤ T.Cb) :
    4 * placeRankTwoOne.TT D L CP AP ^ 2 ≤ LevelStarExponents.h0 L ∧
    placeRankTwoOne.PP D L CP AP * placeRankTwoOne.TT D L CP AP * (D.R.r : ℝ) * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k * placeRankTwoOne.dimY D
      ≤ LevelStarExponents.h0 L ∧
    placeRankTwoOne.PP D L CP AP ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k * (placeRankTwoOne.dimY D : ℝ) ^ 3 ≤ L.sc.b ∧
    placeRankTwoOne.PP D L CP AP * placeRankTwoOne.TT D L CP AP * (placeRankTwoOne.dimY D : ℝ) ^ 2 * Real.log L.sc.b ≤ L.sc.b ∧
    placeRankTwoOne.PP D L CP AP * Real.sqrt L.sc.b ≤ L.sc.b := by
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have hL1 : 1 ≤ L.sc.L := by unfold Scale.L; exact Real.one_le_rpow hx1.le L.sc.eps_pos.le
  have hb1 : 1 ≤ L.sc.b := by unfold Scale.b; exact Real.one_le_exp (by linarith)
  have hlb : 0 ≤ Real.log L.sc.b := Real.log_nonneg hb1
  have hk1 : (1 : ℝ) ≤ D.R.k := by
    have : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
    exact_mod_cast this
  have hm1 : (1 : ℝ) ≤ D.R.m := by
    have : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
    exact_mod_cast this
  have hf1 : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := by unfold Ranks.f Ranks.n; have := D.R.ord_pos; omega
    exact_mod_cast this
  have hr2 : 2 ≤ D.R.r := by unfold Ranks.r; have := D.R.m_add_three_le_k; have := D.R.two_le_m; omega
  have hr1 : (1 : ℝ) ≤ D.R.r := by exact_mod_cast (by omega : 1 ≤ D.R.r)
  have hrN : (D.R.r : ℝ) ≤ (D.R.N D.R.m : ℝ) := by
    have : D.R.r ≤ D.R.N D.R.m := by
      unfold Ranks.r Ranks.N
      have h1 : D.R.m ≤ D.R.m * (D.R.t + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
    exact_mod_cast this
  have hDe : (placeRankTwoOne.dimY D : ℝ) = (T.Dp : ℝ) := by
    have : placeRankTwoOne.dimY D = T.Dp := by rw [T.Dp_eq]; rfl
    exact_mod_cast this
  have hD1 : (1 : ℝ) ≤ (T.Dp : ℝ) := by
    have : 1 ≤ T.Dp := by
      rw [T.Dp_eq]
      have h1 : 0 < D.R.r.choose 2 := Nat.choose_pos hr2
      have h2 : 0 < D.R.f := by unfold Ranks.f Ranks.n; have := D.R.ord_pos; omega
      exact Nat.mul_pos h2 h1
    exact_mod_cast this
  have hZ1 : (1 : ℝ) ≤ zBase L := by
    unfold zBase
    have : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.r := by nlinarith
    nlinarith
  have hP1 : 1 ≤ T.PP := by
    rw [T.PP_eq]
    have h1 := Real.one_le_rpow hZ1 (by linarith [T.eP_ge] : 0 ≤ T.eP)
    have h2 := T.one_le_CP
    nlinarith
  rw [hDe]
  set p : ℝ := placeRankTwoOne.PP D L CP AP with hp
  have hxCp : 1 ≤ L.sc.x ^ T.Cp := Real.one_le_rpow hx1.le T.Cp_nonneg
  have hTTr : placeRankTwoOne.PP D L CP AP ^ 2 * (placeRankTwoOne.dimY D : ℝ) ^ 2 * (D.R.k : ℝ) / (D.R.m : ℝ) =
      p ^ 2 * (T.Dp : ℝ) ^ 2 * (D.R.k : ℝ) / (D.R.m : ℝ) := by rw [hDe]
  have hT0 : 0 ≤ placeRankTwoOne.TT D L CP AP := placeRankTwoOne.TT_nonneg D L CP AP
  have hTO : placeRankTwoOne.TT D L CP AP ≤ (T.TO : ℝ) := by
    refine placeRankTwoOne.TT_le_nat D L CP AP T.TO ?_
    refine le_trans ?_ T.TO_ge
    rw [hTTr]
    have a1 : p ^ 2 ≤ T.PP ^ 4 :=
      (pow_le_pow_left₀ h0 hPP 2).trans (pow_le_pow_right₀ hP1 (by norm_num))
    have a2 : (T.Dp : ℝ) ^ 2 ≤ (T.Dp : ℝ) ^ 3 := pow_le_pow_right₀ hD1 (by norm_num)
    have a3 : p ^ 2 * (T.Dp : ℝ) ^ 2 * (D.R.k : ℝ) ≤ T.PP ^ 4 * (T.Dp : ℝ) ^ 3 * D.R.k := by gcongr
    have a4 : T.PP ^ 4 * (T.Dp : ℝ) ^ 3 * D.R.k ≤ T.PP ^ 4 * (T.Dp : ℝ) ^ 3 * D.R.k * D.R.f :=
      le_mul_of_one_le_right (by positivity) hf1
    have a5 : T.PP ^ 4 * (T.Dp : ℝ) ^ 3 * D.R.k * D.R.f ≤
        T.PP ^ 4 * (T.Dp : ℝ) ^ 3 * D.R.k * D.R.f * L.sc.x ^ T.Cp :=
      le_mul_of_one_le_right (by positivity) hxCp
    have hd : (D.R.m : ℝ) * L.de2 ≤ D.R.m := by
      have := L.thickDensity_le_one; nlinarith
    exact div_le_div₀ (by positivity) (a3.trans (a4.trans a5)) (mul_pos (by linarith) L.thickDensity_pos) hd
  have hTO0 : (0 : ℝ) ≤ (T.TO : ℝ) := Nat.cast_nonneg _
  have c13 : p ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k * (T.Dp : ℝ) ^ 3 ≤ L.sc.b := by
    refine le_trans ?_ T.b_ge
    have e1 : p ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k * (T.Dp : ℝ) ^ 3 ≤
        T.PP ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k * (T.Dp : ℝ) ^ 3 := by gcongr
    have e2 : T.PP ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k * (T.Dp : ℝ) ^ 3 ≤
        T.CbN * (T.PP ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k * (T.Dp : ℝ) ^ 3) :=
      le_mul_of_one_le_left (by positivity) T.CbN_ge
    calc _ ≤ _ := e1.trans e2
      _ = _ := by ring
  refine ⟨?_, ?_, c13, ?_, ?_⟩
  · have h1 : placeRankTwoOne.TT D L CP AP ^ 2 ≤ (T.TO : ℝ) ^ 2 := pow_le_pow_left₀ hT0 hTO 2
    have h2 := T.heightBound_ge_order_sq
    have h3 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
    linarith
  · refine le_trans ?_ T.heightBound_ge_order_product
    have e1 : p * placeRankTwoOne.TT D L CP AP * (D.R.r : ℝ) * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k * (T.Dp : ℝ) ≤
        T.PP * (T.TO : ℝ) * (D.R.N D.R.m : ℝ) * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k * (T.Dp : ℝ) := by
      gcongr
    have e2 : T.PP * (T.TO : ℝ) * (D.R.N D.R.m : ℝ) * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k * (T.Dp : ℝ) ≤
        T.ChT * (T.PP * (T.TO : ℝ) * (D.R.N D.R.m : ℝ) * (D.R.f : ℝ) ^ 2 * (D.R.m : ℝ) ^ 2 * D.R.k *
          (T.Dp : ℝ)) := le_mul_of_one_le_left (by positivity) T.ChT_ge
    calc _ ≤ _ := e1.trans e2
      _ = _ := by ring
  · refine le_trans ?_ T.log_bound_le_sqrt
    have hpx : p ≤ L.sc.x ^ T.Cb :=
      hPP.trans (T.PP_poly.trans (Real.rpow_le_rpow_of_exponent_le hx1.le hCb))
    have e1 : p * placeRankTwoOne.TT D L CP AP * (T.Dp : ℝ) ^ 2 * Real.log L.sc.b ≤
        L.sc.x ^ T.Cb * (T.TO : ℝ) * (T.Dp : ℝ) ^ 2 * Real.log L.sc.b := by gcongr
    calc _ ≤ _ := e1
      _ = _ := by ring
  · have h1 : p ^ 2 ≤ L.sc.b := by
      refine le_trans ?_ c13
      have q1 : (1 : ℝ) ≤ (T.Dp : ℝ) ^ 3 := one_le_pow₀ hD1
      have q0 : 0 ≤ p ^ 2 := by positivity
      calc p ^ 2 ≤ p ^ 2 * (D.R.r : ℝ) := le_mul_of_one_le_right q0 hr1
        _ ≤ p ^ 2 * (D.R.r : ℝ) * D.R.m := le_mul_of_one_le_right (by positivity) hm1
        _ ≤ p ^ 2 * (D.R.r : ℝ) * D.R.m * D.R.k := le_mul_of_one_le_right (by positivity) hk1
        _ ≤ _ := le_mul_of_one_le_right (by positivity) q1
    have h2 : p ≤ Real.sqrt L.sc.b := by
      have := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq h0] at this
    calc p * Real.sqrt L.sc.b ≤ Real.sqrt L.sc.b * Real.sqrt L.sc.b :=
          mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
      _ = L.sc.b := Real.mul_self_sqrt (by linarith)
end Formalism.MainNotions.DIV
