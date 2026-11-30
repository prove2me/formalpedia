-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.smooth_weight_general
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T08:21:39.291945+00:00
-- url     : https://prove2.me/submissions/cc8a2004-e34a-4506-b55b-90746c77cdfc

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Theorems.hex_b5.hex_cd.Thm_Formalism_LFunctionChainParameters_LBr2_gchi_eq_schi
import Theorems.hex_3d.hex_81.Thm_Formalism_ZeroFreeDirichlet_chebyshev_character_explicit_general
import Theorems.hex_f1.hex_5d.Thm_Formalism_ZeroFreeDirichlet_perron_error_terms_sum_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology ArithmeticFunction DirichletCharacter
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBr2
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
set_option maxHeartbeats 1000000
namespace Formalism.LFunctionChainParameters.LBr2
theorem _root_.solution : SmoothGen := by
  intro hP hRS hD hRight c₁ hc₁ hc₁'
  obtain ⟨CD, hCD⟩ := hD c₁ hc₁ hc₁'
  obtain ⟨C₀, hC₀, hR⟩ := hRight
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max CD 0 := ⟨_, rfl⟩
  have hC : 0 ≤ C := hCdef ▸ le_max_right _ _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 2 * Real.pi * Real.exp 1 * (1 + C₀) + 6 * Real.exp 1 * (C + 1) +
      16 * (C / c₁ + 24 / c₁ ^ 2) + 8 / c₁ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    have ha1 : 0 ≤ 2 * Real.pi * Real.exp 1 * (1 + C₀) := mul_nonneg (by positivity) (by linarith)
    have ha2 : 0 ≤ 6 * Real.exp 1 * (C + 1) := mul_nonneg (by positivity) (by linarith)
    have ha3 : 0 ≤ 16 * (C / c₁ + 24 / c₁ ^ 2) :=
      mul_nonneg (by norm_num) (add_nonneg (div_nonneg hC hc₁.le) (by positivity))
    have ha4 : 0 ≤ 8 / c₁ := by positivity
    rw [hAdef]; linarith
  refine ⟨2 * A, by positivity, ?_⟩
  intro q _ χ hχ hE y hy
  have hD' : ∀ s : ℂ, Formalism.ZeroFreeDirichlet.InRegion (c₁ / 2) q s → (∀ β ∈ (∅ : Finset ℝ), s ≠ (β : ℂ)) →
      ‖Formalism.ZeroFreeDirichlet.negLD χ s + ∑ β ∈ (∅ : Finset ℝ), 1 / (s - (β : ℂ))‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 2)) ^ 2 :=
    fun s h1 h2 => (hCD q χ ∅ hχ hE s h1 h2).trans
      (mul_le_mul_of_nonneg_right (hCdef ▸ le_max_left _ _) (sq_nonneg _))
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hy0 : 0 < y := by linarith
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = Real.log y := ⟨_, rfl⟩
  have hv0 : 0 < v := hv ▸ Real.log_pos (by linarith)
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = Real.sqrt v := ⟨_, rfl⟩
  have hvs : v = s ^ 2 := by rw [hsdef]; exact (Real.sq_sqrt hv0.le).symm
  have hs0 : 0 < s := by rw [hsdef]; exact Real.sqrt_pos.mpr hv0
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = Real.log q + 2 + s := ⟨_, rfl⟩
  have hM2 : 2 ≤ M := by rw [hM]; linarith
  have hMs : s ≤ M := by rw [hM]; linarith
  have hM0 : 0 < M := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = c₁ / 16 * v / M := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; positivity
  have hτM : τ * M = c₁ / 16 * v := by rw [hτ]; field_simp
  have hτs : τ ≤ s := by
    have h1 : τ * M ≤ s * M := by
      rw [hτM, hvs]
      have : c₁ / 16 * s ^ 2 ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
      have : s * s ≤ s * M := mul_le_mul_of_nonneg_left hMs hs0.le
      nlinarith
    exact le_of_mul_le_mul_right h1 hM0
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = Real.exp τ := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = Real.exp (-τ) := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hTdef]; exact Real.one_le_exp hτ0
  have hT0 : 0 < T := by linarith
  have hTX : T * X = 1 := by rw [hTdef, hXdef, ← Real.exp_add]; simp
  have hX0 : 0 < X := by rw [hXdef]; exact Real.exp_pos _
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = Real.log ((q : ℝ) * (T + 2)) := ⟨_, rfl⟩
  obtain ⟨σ₁, hσ₁, hmain⟩ :=
    Formalism.ZeroFreeDirichlet.chebyshev_character_explicit_general hP hRS c₁ C C₀ hc₁ hc₁' hC hC₀ χ ∅ hχ hE hD' (hR q χ) y T L hy hT1 hLdef.symm
  rw [Finset.sum_empty, add_zero, ← gchi_eq_schi, ← hv] at hmain
  have hlogT : Real.log (T + 2) ≤ 2 + τ := by
    rw [Real.log_le_iff_le_exp (by linarith), Real.exp_add, ← hTdef]
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
    have := mul_le_mul_of_nonneg_right h3 hT0.le
    linarith
  have hLM : L ≤ M := by
    rw [hLdef, Real.log_mul (by linarith) (by linarith), hM]
    linarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by nlinarith)]
    have := Real.exp_one_lt_d9
    nlinarith
  have hL0 : 0 ≤ L := by linarith
  have hW1 : 1 ≤ M + v := by linarith
  have hP1 : 1 ≤ (M + v) ^ 3 := one_le_pow₀ hW1
  have hW3 : M + v ≤ (M + v) ^ 3 := le_self_pow₀ hW1 (by norm_num)
  have h23 : (M + v) ^ 2 ≤ (M + v) ^ 3 := pow_le_pow_right₀ hW1 (by norm_num)
  have hLW : L ≤ M + v := by linarith
  have hℓP : v ≤ (M + v) ^ 3 := by linarith
  have hL2P : L ^ 2 ≤ (M + v) ^ 3 := (pow_le_pow_left₀ hL0 hLW 2).trans h23
  have hL3P : L ^ 3 ≤ (M + v) ^ 3 := pow_le_pow_left₀ hL0 hLW 3
  have hLP : L ≤ (M + v) ^ 3 := by linarith
  have hyσ0 : 0 ≤ y ^ σ₁ := Real.rpow_nonneg hy0.le _
  have hterms := Formalism.ZeroFreeDirichlet.perron_error_terms_sum_bound C C₀ c₁ y T X L ((M + v) ^ 3) (y ^ σ₁) v hc₁ hC hC₀ hy0
    hT1 hTX hL0 hyσ0 hℓP hP1 hL2P hL3P hLP
  rw [← hAdef] at hterms
  have htot := hmain.trans hterms
  have hWX : T * y ^ σ₁ ≤ y * X := by
    have hgap : 4 * τ ≤ v * (1 - σ₁) := by
      have h1 : c₁ / (4 * M) ≤ c₁ / (4 * L) := div_le_div_of_nonneg_left hc₁.le (by linarith) (by linarith)
      have h2 : c₁ / (4 * M) ≤ 1 - σ₁ := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hv0.le
      have e : v * (c₁ / (4 * M)) = 4 * τ := by rw [hτ]; field_simp; ring
      linarith
    have hyexp : y = Real.exp v := by rw [hv, Real.exp_log hy0]
    rw [Real.rpow_def_of_pos hy0, ← hv, hTdef, hXdef, hyexp, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hfinal : ‖Gchi χ y‖ ≤ 2 * A * y * (M + v) ^ 3 * X := by
    calc ‖Gchi χ y‖ ≤ A * (M + v) ^ 3 * (y * X + T * y ^ σ₁) := htot
      _ ≤ A * (M + v) ^ 3 * (y * X + y * X) := by gcongr
      _ = 2 * A * y * (M + v) ^ 3 * X := by ring
  have eX : X = Real.exp (-(c₁ / 16) * v / M) := by
    rw [hXdef, hτ]; congr 1; ring
  rw [← hv, ← hsdef, ← hM, ← eX]
  exact hfinal
end Formalism.LFunctionChainParameters.LBr2
