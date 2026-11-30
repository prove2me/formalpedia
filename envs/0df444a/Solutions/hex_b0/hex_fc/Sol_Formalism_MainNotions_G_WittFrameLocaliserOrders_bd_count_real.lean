-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_count_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:35.671028+00:00
-- url     : https://prove2.me/submissions/2254fbcd-dbe6-45c8-bb70-31fcbc36ac79

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (n N G N1 u M P de h lx R B : ℝ)
    (hR : 13 ≤ R) (hh : 0 ≤ h) (hde : 0 < de) (hlx : 1 ≤ lx) (hP0 : 0 < P) (hP1 : P ≤ 1)
    (hud1 : 1 ≤ u * de) (hud2 : u * de ≤ 2) (hM1 : (h + 3) * lx / P ≤ M) (hM2 : M ≤ (h + 3) * lx / P + 1)
    (hG : G = (M + 5) * (R * u)) (hB : B ≤ 2 * ((h + 3) * lx))
    (hN1 : N1 ≤ max (6 * Real.exp 1 * G * de) B + 2)
    (hn0 : 0 ≤ n) (hN0 : 0 ≤ N) (h3 : 3 * G ≤ n) (h1 : n ≤ N * G) (h2 : N * G ≤ N1 * (n + G)) :
    n * de / ((((h + 3) / P + 6) * R * 2) * lx) ≤ N ∧ N ≤ 40 * n * de := by
  have hh3 : 0 ≤ (h + 3) * lx := by positivity
  have hq : 0 ≤ (h + 3) * lx / P := by positivity
  have hq1 : (h + 3) * lx ≤ (h + 3) * lx / P := by
    rw [le_div_iff₀ hP0]
    exact mul_le_of_le_one_right hh3 hP1
  have hM0 : 0 ≤ M := le_trans hq hM1
  have hGde : G * de = (M + 5) * R * (u * de) := by rw [hG]; ring
  have hMR : 0 ≤ (M + 5) * R := by positivity
  have hup : G * de ≤ (M + 5) * R * 2 := by rw [hGde]; exact mul_le_mul_of_nonneg_left hud2 hMR
  have hlo : (M + 5) * R ≤ G * de := by rw [hGde]; exact le_mul_of_one_le_right hMR hud1
  have hc0 : 0 ≤ (h + 3) / P := by positivity
  have hM5 : M + 5 ≤ ((h + 3) / P + 6) * lx := by
    have e : (h + 3) * lx / P = (h + 3) / P * lx := by ring
    rw [e] at hM2
    nlinarith
  have hR0 : 0 ≤ R := by linarith
  have hCe : G * de ≤ (((h + 3) / P + 6) * R * 2) * lx := by
    calc G * de ≤ (M + 5) * R * 2 := hup
      _ ≤ (((h + 3) / P + 6) * lx) * R * 2 := by gcongr
      _ = _ := by ring
  have hMR5 : M + 5 ≤ (M + 5) * R := le_mul_of_one_le_right (by linarith) (by linarith)
  have hG5 : 5 ≤ G * de := by linarith
  have hGpos : 0 < G := by
    by_contra hneg
    have : G * de ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hde.le
    linarith
  constructor
  · rw [div_le_iff₀ (by positivity)]
    calc n * de ≤ N * G * de := by gcongr
      _ = N * (G * de) := by ring
      _ ≤ N * ((((h + 3) / P + 6) * R * 2) * lx) := by gcongr
  · have he1 : 1 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    have he2 := Real.exp_one_lt_d9
    have hA : B ≤ 6 * Real.exp 1 * G * de := by
      have : 6 * (G * de) ≤ 6 * Real.exp 1 * G * de := by nlinarith
      linarith
    rw [max_eq_left hA] at hN1
    have hN1' : N1 ≤ 16.8 * (G * de) := by nlinarith
    have hnG : n + G ≤ 4 / 3 * n := by linarith
    have hfin : N * G ≤ (22.4 * de * n) * G := by
      calc N * G ≤ N1 * (n + G) := h2
        _ ≤ (16.8 * (G * de)) * (n + G) := by gcongr
        _ ≤ (16.8 * (G * de)) * (4 / 3 * n) := by gcongr
        _ = (22.4 * de * n) * G := by ring
    have := le_of_mul_le_mul_right hfin hGpos
    have hnd : 0 ≤ n * de := by positivity
    linarith
end Formalism.MainNotions.G.WittFrameLocaliserOrders
