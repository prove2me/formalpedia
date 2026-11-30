-- Prove2me | solution 1 for Formalism.MainNotions.DIV.SizeL3body_of_Set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:42:37.898278+00:00
-- url     : https://prove2.me/submissions/06249581-88bb-4577-b756-122281b29da9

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
import Theorems.hex_62.hex_92.Thm_Formalism_MainNotions_DIV_one_le_rdE
import Theorems.hex_22.hex_f8.Thm_Formalism_MainNotions_DIV_normU_le_of_Set
import Theorems.hex_ba.hex_6c.Thm_Formalism_MainNotions_DIV_wI_cast_h
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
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
theorem _root_.solution (D : D7) (L : SizeData₂ D) (Cn CP AP Cq Cs C6 : ℝ) (hCn : 0 ≤ Cn)
    (hSet : ∀ j, 1 ≤ j → j ≤ D.R.m → placeRankTwoOne.SizeSettingLemmaThree D L Cn CP AP Cq j (placeRankTwoOne.wI D j))
    (hSz : placeRankTwoOne.Sizes D L Cs) (hEta : Formalism.MainNotions.SizeEta L) :
    ∀ j ∈ SizeData₂.lifts D,
      (∑ τ : D.what₂.Tau, DV.wSz D j τ *
          (2 * placeRankTwoOne.qS D j * (2 * Real.log (placeRankTwoOne.rdK D) - Real.log D.host.rdE))) +
        2 * C6 * placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j) + 2 * L.sc.b ≤ (6 + 8 * max C6 0 * (7 + Cn)) * L.B0 * Real.log (Real.log L.sc.x) := by
  intro j hj
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.1 hj
  have hS := hSet j hj1 hj2
  have hU := normU_le_of_Set D L Cn CP AP Cq Cs hCn j _ hS hSz hEta
  obtain ⟨-, -, -, -, -, hwin, -, -, -, -, -, -, -, -, -, -, -, -, -, hld, -⟩ := hS
  obtain ⟨-, hrd, hdl, h4x, hll, -⟩ := hSz
  have hx1 : 1 < L.sc.x := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have hL1 : 1 ≤ L.sc.L := by unfold Scale.L; exact Real.one_le_rpow hx1.le L.sc.eps_pos.le
  have hb1 : 1 ≤ L.sc.b := by unfold Scale.b; exact Real.one_le_exp (by linarith)
  have hlb : Real.log L.sc.b = L.sc.L := by unfold Scale.b; exact Real.log_exp _
  have hB0 : L.B0 = (D.R.f : ℝ) * D.R.m * L.sc.b * L.sc.L := rfl
  have hm1 : (1 : ℝ) ≤ D.R.m := by
    have : 1 ≤ D.R.m := by have := D.R.two_le_m; omega
    exact_mod_cast this
  have hf1 : (1 : ℝ) ≤ D.R.f := by
    have : 1 ≤ D.R.f := by unfold Ranks.f Ranks.n; have := D.R.ord_pos; omega
    exact_mod_cast this
  have hw0 : 0 ≤ L.sc.w'' D.R.n := by
    unfold Scale.w'' Scale.b' Scale.a Scale.X' Scale.b; positivity
  have hrd1 := one_le_rdE D
  have hlrd : 0 ≤ Real.log D.host.rdE := Real.log_nonneg hrd1
  have hG : 2 * Real.log (placeRankTwoOne.rdK D) - Real.log D.host.rdE ≤ L.sc.L := by
    unfold placeRankTwoOne.rdK
    rw [Real.log_sqrt (Nat.cast_nonneg _)]
    have h1 : L.sc.x ^ (L.sc.eps / 4) ≤ L.sc.L := by
      unfold Scale.L
      exact Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [L.sc.eps_pos])
    linarith
  have hq0 : 0 ≤ placeRankTwoOne.qS D j := by
    unfold placeRankTwoOne.qS
    have : (j : ℝ) ≤ D.R.m := by exact_mod_cast hj2
    linarith
  have hqm : placeRankTwoOne.qS D j ≤ D.R.m := by
    unfold placeRankTwoOne.qS
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    linarith
  have hfmb : 0 ≤ (D.R.f : ℝ) * D.R.m * L.sc.b := by positivity
  have hbB : L.sc.b ≤ L.B0 := by
    rw [hB0]
    have h1 : L.sc.b ≤ (D.R.f : ℝ) * D.R.m * L.sc.b := by
      have : (1 : ℝ) ≤ (D.R.f : ℝ) * D.R.m := by nlinarith
      nlinarith
    exact h1.trans (le_mul_of_one_le_right hfmb hL1)
  have hBnn : 0 ≤ L.B0 := by linarith

  have hT1 : (∑ τ : D.what₂.Tau, DV.wSz D j τ *
      (2 * placeRankTwoOne.qS D j * (2 * Real.log (placeRankTwoOne.rdK D) - Real.log D.host.rdE))) ≤ 4 * L.B0 := by
    calc _ ≤ ∑ _τ : D.what₂.Tau, 2 * L.sc.b * (2 * D.R.m * L.sc.L) := by
          refine Finset.sum_le_sum fun τ _ => ?_
          rw [← wI_cast_h D j τ]
          have hw := hwin τ
          have h1 : 2 * placeRankTwoOne.qS D j * (2 * Real.log (placeRankTwoOne.rdK D) - Real.log D.host.rdE) ≤
              2 * D.R.m * L.sc.L :=
            (mul_le_mul_of_nonneg_left hG (by linarith)).trans
              (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
          exact (mul_le_mul_of_nonneg_left h1 (by linarith)).trans
            (mul_le_mul_of_nonneg_right hw.2 (by positivity))
      _ = 4 * L.B0 := by
          rw [Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, nsmul_eq_mul, hB0]; ring

  have hll0 : 0 ≤ Real.log (Real.log L.sc.x) := by linarith
  have hlx : Real.log L.sc.x ≤ L.sc.L :=
    (Real.log_le_log hx0 (by linarith)).trans h4x
  have hlx0 : 0 ≤ Real.log L.sc.x := Real.log_nonneg hx1.le
  have hlbr : Real.log (L.sc.b * D.host.rdE) = L.sc.L + Real.log D.host.rdE := by
    rw [Real.log_mul (by linarith) (by linarith), hlb]
  have hLL : placeRankTwoOne.LL0 D L ≤ 4 * L.sc.L * Real.log (Real.log L.sc.x) := by
    unfold placeRankTwoOne.LL0
    rw [hlbr]
    have h1 : (L.sc.L + Real.log D.host.rdE) * Real.log (Real.log L.sc.x) ≤
        2 * L.sc.L * Real.log (Real.log L.sc.x) := mul_le_mul_of_nonneg_right (by linarith) hll0
    have h2 : L.sc.L ≤ L.sc.L * Real.log (Real.log L.sc.x) := le_mul_of_one_le_right (by linarith) hll
    linarith
  have hLL0 : 0 ≤ placeRankTwoOne.LL0 D L := by
    unfold placeRankTwoOne.LL0
    rw [hlbr]
    have := abs_nonneg L.logDerivativeAtOne
    have : 0 ≤ (L.sc.L + Real.log D.host.rdE) * Real.log (Real.log L.sc.x) :=
      mul_nonneg (by linarith) hll0
    linarith
  have hU0 : 0 ≤ placeRankTwoOne.normU D j (placeRankTwoOne.wI D j) := by
    unfold placeRankTwoOne.normU
    exact Finset.sum_nonneg fun τ _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have hprod : placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j) ≤
      4 * L.sc.L * Real.log (Real.log L.sc.x) * ((7 + Cn) * ((D.R.f : ℝ) * D.R.m * L.sc.b)) :=
    mul_le_mul hLL hU hU0 (by positivity)
  have hT2 : 2 * C6 * placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j) ≤
      8 * max C6 0 * (7 + Cn) * L.B0 * Real.log (Real.log L.sc.x) := by
    have h0 : 0 ≤ placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j) := mul_nonneg hLL0 hU0
    calc 2 * C6 * placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j)
        = 2 * C6 * (placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j)) := by ring
      _ ≤ 2 * max C6 0 * (placeRankTwoOne.LL0 D L * placeRankTwoOne.normU D j (placeRankTwoOne.wI D j)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C6 0]) h0
      _ ≤ 2 * max C6 0 * (4 * L.sc.L * Real.log (Real.log L.sc.x) *
            ((7 + Cn) * ((D.R.f : ℝ) * D.R.m * L.sc.b))) :=
          mul_le_mul_of_nonneg_left hprod (by linarith [le_max_right C6 0])
      _ = _ := by rw [hB0]; ring
  have hBl : L.B0 ≤ L.B0 * Real.log (Real.log L.sc.x) := le_mul_of_one_le_right hBnn hll
  have hfin : (6 + 8 * max C6 0 * (7 + Cn)) * L.B0 * Real.log (Real.log L.sc.x) =
      6 * (L.B0 * Real.log (Real.log L.sc.x)) +
        8 * max C6 0 * (7 + Cn) * L.B0 * Real.log (Real.log L.sc.x) := by ring
  rw [hfin]
  linarith
end Formalism.MainNotions.DIV
