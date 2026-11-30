-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.band_ratio_le_rpow_neg_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:38:44.857029+00:00
-- url     : https://prove2.me/submissions/914be268-8c1f-4b69-b954-ac8d9f27d6b9

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {D : D7} (L : SizeData₂ D) (K : Consts) (hKn : K.Nonneg) (hN : SizeN L) (hK : SizeK L)
    (hN1 : (N1 L.sc : ℝ) ≤ L.sc.x ^ (L.sc.eps / 100)) (hlog : Real.log L.sc.x ≤ L.sc.x ^ L.sc.eps)
    (hc : 2 * (8 + K.rho) * K.La ≤ L.sc.x ^ (1 / 2 : ℝ)) : rho D K L.sc ≤ L.sc.x ^ (-2 : ℝ) := by
  obtain ⟨hLa0, hrho0, _⟩ := hKn
  obtain ⟨_, hN2⟩ := hN
  obtain ⟨hK1, _⟩ := hK
  have hθ : szTh L = L.sc.eps / 100 := rfl
  rw [hθ] at hN2 hK1
  unfold rho Nstar La Scale.delta1
  set x := L.sc.x with hxdef
  set ε := L.sc.eps with hεdef
  have hx1 : 1 < x := L.sc.one_lt_alt
  have hx0 : 0 < x := lt_trans one_pos hx1
  have hε : 0 < ε := L.sc.eps_pos
  set T := x ^ (ε / 100) with hT
  set n : ℝ := (D.R.n : ℝ) with hn
  set k : ℝ := (D.R.k : ℝ) with hk
  set N : ℝ := (N1 L.sc : ℝ) with hNN
  have hT0 : 0 < T := Real.rpow_pos_of_pos hx0 _
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hk00 : 0 < x ^ (9 / 2 + 10 * ε - ε / 100) := Real.rpow_pos_of_pos hx0 _
  have hk0 : 0 < k := lt_of_lt_of_le hk00 hK1
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have hla : Real.log L.sc.a = Real.log x + x ^ ε := by
    unfold Scale.a Scale.b Scale.L
    rw [Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hla0 : 0 ≤ Real.log L.sc.a := by
    rw [hla]
    have := Real.log_pos hx1
    positivity
  have hla1 : Real.log L.sc.a ≤ 2 * x ^ ε := by rw [hla]; linarith
  set E := x ^ (2 + 8 * ε + ε / 100) * x ^ (-(ε / 8)) * x ^ ε with hE
  have hE0 : 0 < E := by positivity
  have hTE : T ≤ E := by
    rw [hE, hT, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    apply Real.rpow_le_rpow_of_exponent_le hx1.le
    linarith
  have hd0 : 0 < x ^ (-(ε / 8)) := Real.rpow_pos_of_pos hx0 _
  have b1 : 4 * (2 * n * x ^ (-(ε / 8))) * x ^ ε ≤ 8 * E := by
    have : n * x ^ (-(ε / 8)) * x ^ ε ≤ E := by rw [hE]; gcongr
    linarith
  have b2 : K.rho * N ≤ K.rho * E := mul_le_mul_of_nonneg_left (le_trans hN1 hTE) hrho0
  have b3 : K.La * N ^ 2 * Real.log L.sc.a ≤ K.La * T ^ 2 * (2 * x ^ ε) := by gcongr
  have b30 : 0 ≤ K.La * N ^ 2 * Real.log L.sc.a := by positivity
  have e1 : 4 * (2 * n * x ^ (-(ε / 8))) * x ^ ε * (K.La * N ^ 2 * Real.log L.sc.a) / k +
      K.rho * N * (K.La * N ^ 2 * Real.log L.sc.a) / k =
      (4 * (2 * n * x ^ (-(ε / 8))) * x ^ ε + K.rho * N) * (K.La * N ^ 2 * Real.log L.sc.a) / k := by ring
  rw [e1]
  have s1 : (4 * (2 * n * x ^ (-(ε / 8))) * x ^ ε + K.rho * N) * (K.La * N ^ 2 * Real.log L.sc.a) ≤
      ((8 + K.rho) * E) * (K.La * T ^ 2 * (2 * x ^ ε)) := by
    apply mul_le_mul (by linarith) b3 b30 (by positivity)
  have s2 : (4 * (2 * n * x ^ (-(ε / 8))) * x ^ ε + K.rho * N) * (K.La * N ^ 2 * Real.log L.sc.a) / k ≤
      ((8 + K.rho) * E) * (K.La * T ^ 2 * (2 * x ^ ε)) / x ^ (9 / 2 + 10 * ε - ε / 100) := by
    calc _ ≤ ((8 + K.rho) * E) * (K.La * T ^ 2 * (2 * x ^ ε)) / k := by gcongr
      _ ≤ _ := by gcongr
  refine le_trans s2 ?_
  have e2 : ((8 + K.rho) * E) * (K.La * T ^ 2 * (2 * x ^ ε)) / x ^ (9 / 2 + 10 * ε - ε / 100) =
      (2 * (8 + K.rho) * K.La) * (E * T ^ 2 * x ^ ε / x ^ (9 / 2 + 10 * ε - ε / 100)) := by ring
  rw [e2]
  have e3 : E * T ^ 2 * x ^ ε / x ^ (9 / 2 + 10 * ε - ε / 100) = x ^ (-5 / 2 - ε / 8 + ε / 25) := by
    rw [hE, hT, ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_sub hx0]
    congr 1
    push_cast
    ring
  rw [e3]
  have e4 : x ^ (-5 / 2 - ε / 8 + ε / 25) ≤ x ^ (-5 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)
  have hc0 : 0 ≤ 2 * (8 + K.rho) * K.La := by positivity
  calc 2 * (8 + K.rho) * K.La * x ^ (-5 / 2 - ε / 8 + ε / 25)
      ≤ x ^ (1 / 2 : ℝ) * x ^ (-5 / 2 : ℝ) := mul_le_mul hc e4 (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)
    _ = x ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hx0]
        norm_num
end Formalism.MainNotions.G.TopChoiceBounds
