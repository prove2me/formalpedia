-- Prove2me | solution 1 for Formalism.L2.Col.numbersC_logAvC_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:39:13.99409+00:00
-- url     : https://prove2.me/submissions/7f8ecfba-34b6-48ed-b5d1-6f6c41b464dc

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_RowFormsRat
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_f9.hex_bc.Def_Formalism_SizeWindowBrackets_Chain2aCoreNoAnalytic
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_62.hex_f4.Def_Formalism_FormalDegreeBessel_StatementDS
import Definitions.hex_60.hex_5f.Def_Formalism_FormalDegreeBessel_FdegFactorial
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
import Theorems.hex_64.hex_2b.Thm_Formalism_L2_Col_one_lt_logAvC
import Theorems.hex_3b.hex_84.Thm_Formalism_L2_Col_log_av_logAvC
import Theorems.hex_8c.hex_c4.Thm_Formalism_L2_Col_ifz_bprime_ge
import Theorems.hex_03.hex_dc.Thm_P2M_Formalism_L2_Col_ifz_b__le_a_ab50586b9e62
import Theorems.hex_cb.hex_44.Thm_Formalism_L2_Col_ifz_logAvC_le
import Theorems.hex_eb.hex_78.Thm_Formalism_L2_Col_numbersC_of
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
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
namespace Formalism.L2.Col
theorem _root_.solution (X : Fields) (hv : 1 ≤ vC X) (R : Ranks) (C₀ : ℝ) (hC : 0 ≤ C₀) (eps : ℝ) :
    ∃ Λ : ℝ, ∀ n : ScNum, n.sc.eps = eps → Λ ≤ n.sc.L → n.C0 = C₀ → ∀ (Pr : Primes X) (u : Pr.Word),
      logTC Pr u ≤ C₀ * R.m * logAvC X n → loggC Pr ≤ C₀ * logAvC X n → 0 ≤ n.eta → 0 ≤ n.Sc → n.Sc + n.eta ≤ n.sc.b' / 2 →
      NumbersC Pr R u n.C0 n.sc.a n.sc.b' (logAvC X n) n.eta n.Sc := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 / eps + 1 + Real.log (vC X) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = (R.N R.m : ℝ) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = N * (1 + C₀ * R.m) := ⟨_, rfl⟩
  obtain ⟨A2, hA2⟩ : ∃ A : ℝ, A = 2 * (R.m : ℝ) * R.t := ⟨_, rfl⟩
  obtain ⟨A3, hA3⟩ : ∃ A : ℝ, A = (1 + 2 * C₀) * (R.m : ℝ) ^ 3 * N := ⟨_, rfl⟩
  refine ⟨max 8 (8 * (|K * D| + A2 + A3 + 1)), fun n he hΛ hC0 Pr u hT hg heta hS hSe => ?_⟩
  rw [hC0]
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ R.N R.m := by unfold Ranks.N; have := R.m_add_three_le_k; omega
    rw [hN]; exact_mod_cast this
  have hm0 : (0 : ℝ) ≤ R.m := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ R.t := Nat.cast_nonneg _
  have hA20 : 0 ≤ A2 := by rw [hA2]; positivity
  have hN0 : 0 ≤ N := by linarith
  have hA30 : 0 ≤ A3 := by rw [hA3]; positivity
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hab := abs_nonneg (K * D)
  have h8 : 8 ≤ n.sc.L := le_trans (le_max_left _ _) hΛ
  have h8c : 8 * (|K * D| + A2 + A3 + 1) ≤ n.sc.L := le_trans (le_max_right _ _) hΛ
  have hb := ifz_bprime_ge n.sc _ h8 h8c
  have hL1 : 1 ≤ n.sc.L := by linarith
  have hcL : |K * D| + A2 + A3 + 1 ≤ (|K * D| + A2 + A3 + 1) * n.sc.L := le_mul_of_one_le_right (by linarith) hL1
  have hLL := ifz_logAvC_le X n hv
  rw [he, ← hD] at hLL
  have hLL1 := one_lt_logAvC X n hv
  have hKLL : K * logAvC X n ≤ n.sc.b' := by
    have h1 : K * logAvC X n ≤ K * (D * n.sc.L) := mul_le_mul_of_nonneg_left hLL hK0
    have h2 : K * (D * n.sc.L) ≤ |K * D| * n.sc.L := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
    have h3 : |K * D| * n.sc.L ≤ (|K * D| + A2 + A3 + 1) * n.sc.L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  have hmt : A2 ≤ n.sc.b' := by linarith
  have hpow : A3 ≤ n.sc.b' := by linarith
  have hb1 : 1 ≤ n.sc.b' := by linarith
  have hTn : 0 ≤ logTC Pr u := Real.log_natCast_nonneg _
  have hLL0 : 0 ≤ logAvC X n := by linarith
  have hCm : 0 ≤ C₀ * R.m * logAvC X n := by positivity
  refine numbersC_of Pr R u hLL1.le hv (log_av_logAvC X n) hb1 (ifz_b'_le_a n.sc) hT hg heta hS ?_ ?_ ?_ ?_
  · have : (R.m : ℝ) * R.t ≤ n.sc.b' / 2 := by rw [hA2] at hmt; linarith
    linarith
  · have h1 : N * (logAvC X n + logTC Pr u) ≤ K * logAvC X n := by
      have : N * (logAvC X n + logTC Pr u) ≤ N * (logAvC X n + C₀ * R.m * logAvC X n) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [hK]; linarith [show N * (logAvC X n + C₀ * R.m * logAvC X n) = N * (1 + C₀ * R.m) * logAvC X n by ring]
    rw [← hN]
    have e : N ^ 2 * (logAvC X n + logTC Pr u) = N * (N * (logAvC X n + logTC Pr u)) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (h1.trans hKLL) (by linarith)
  · have h0 : C₀ * R.m * logAvC X n ≤ N * (C₀ * R.m * logAvC X n) := le_mul_of_one_le_left hCm hN1
    have h1 : N * logAvC X n + logTC Pr u ≤ K * logAvC X n := by
      rw [hK]; linarith [show N * (1 + C₀ * R.m) * logAvC X n = N * logAvC X n + N * (C₀ * R.m * logAvC X n) by ring]
    rw [← hN]
    linarith
  · rw [hA3, hN] at hpow; exact hpow
end Formalism.L2.Col
