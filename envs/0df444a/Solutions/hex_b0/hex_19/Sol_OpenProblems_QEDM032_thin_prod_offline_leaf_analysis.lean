-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_prod_offline_leaf_analysis
-- status  : ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-02T22:37:43.587446+00:00
-- url     : https://prove2.me/submissions/813ba8bd-9e50-4c84-8791-9bc9518582e1

import Mathlib
import Definitions.hex_b3.hex_43.Def_QED_M032
import Definitions.hex_43.hex_df.Def_QED_M032_Offline
import Definitions.hex_a4.hex_9f.Def_QED_M032_OfflineConstruction

namespace OpenProblems.QEDM032

noncomputable section

lemma padLevel_pos (D : ℕ) : 0 < padLevel D := by
  unfold padLevel
  split <;> omega

lemma le_pow_padLevel (D : ℕ) : D ≤ 4 ^ padLevel D := by
  unfold padLevel
  split
  · omega
  · rename_i h
    have hlt : D - 1 < 4 ^ (Nat.log 4 (D - 1) + 1) :=
      Nat.lt_pow_succ_log_self (b := 4) (by norm_num) (D - 1)
    omega

lemma pow_padLevel_sub_one_lt (D : ℕ) (hD : 2 ≤ D) :
    4 ^ (padLevel D - 1) < D := by
  unfold padLevel
  rw [if_neg (by omega)]
  have hpos : D - 1 ≠ 0 := by omega
  have h1 : 4 ^ Nat.log 4 (D - 1) ≤ D - 1 := Nat.pow_log_le_self 4 hpos
  have h2 : Nat.log 4 (D - 1) + 1 - 1 = Nat.log 4 (D - 1) := by omega
  rw [h2]
  omega

lemma padLevel_le_log (D : ℕ) (hD : 2 ≤ D) :
    (padLevel D : ℝ) ≤ Real.log (D : ℝ) / (2 * Real.log 2) + 1 := by
  have hlt := pow_padLevel_sub_one_lt D hD
  have hpos : (0 : ℝ) < (4 : ℝ) ^ (padLevel D - 1) := by positivity
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hlog : Real.log ((4 : ℝ) ^ (padLevel D - 1)) < Real.log (D : ℝ) := by
    apply Real.log_lt_log hpos
    exact_mod_cast hlt
  rw [Real.log_pow] at hlog
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  rw [h4] at hlog
  have hm : ((padLevel D - 1 : ℕ) : ℝ) = (padLevel D : ℝ) - 1 := by
    have h1 : 1 ≤ padLevel D := padLevel_pos D
    push_cast [Nat.cast_sub h1]
    ring
  rw [hm] at hlog
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h' : (padLevel D : ℝ) - 1 < Real.log (D : ℝ) / (2 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    linarith
  linarith

/-- The exponential factor of the leaf bound is at most `D^{-2γ}`. -/
lemma exp_bound {m : ℕ} (hm : 0 < m) {g γ : ℝ} (hγ : 0 < γ)
    (hg : 2 * γ * Real.log 2 < g) {D : ℕ} (hD : 1 ≤ D) (hDm : D ≤ 4 ^ m) :
    Real.exp (-(2 * (m : ℝ) * g)) ≤ (D : ℝ) ^ (-2 * γ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  -- Step 1: `exp (-2 m g) ≤ exp (-4 m γ log 2)`.
  have hstep1 : Real.exp (-(2 * (m : ℝ) * g)) ≤
      Real.exp (-(4 * (m : ℝ) * γ * Real.log 2)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  -- Step 2: `exp (-4 m γ log 2) = 2 ^ (-(4 m γ))`.
  have hstep2 : Real.exp (-(4 * (m : ℝ) * γ * Real.log 2)) =
      (2 : ℝ) ^ (-(4 * (m : ℝ) * γ)) := by
    rw [show -(4 * (m : ℝ) * γ * Real.log 2) = Real.log 2 * (-(4 * (m : ℝ) * γ)) by ring]
    rw [Real.exp_mul, Real.exp_log (by norm_num)]
  -- Step 3: `2 ^ (-(4 m γ)) = (4 ^ m) ^ (-2 γ)`.
  have hstep3 : (2 : ℝ) ^ (-(4 * (m : ℝ) * γ)) = ((4 : ℝ) ^ m) ^ (-2 * γ) := by
    have h4pow : ((4 : ℝ) ^ m) = 2 ^ (2 * m) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    rw [h4pow]
    rw [show -(4 * (m : ℝ) * γ) = ((2 * m : ℕ) : ℝ) * (-2 * γ) by push_cast; ring]
    rw [Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * m) (-2 * γ)]
  -- Step 4: `(4 ^ m) ^ (-2 γ) ≤ D ^ (-2 γ)`.
  have hstep4 : ((4 : ℝ) ^ m) ^ (-2 * γ) ≤ (D : ℝ) ^ (-2 * γ) := by
    apply Real.rpow_le_rpow_of_nonpos hDR
    · exact_mod_cast hDm
    · nlinarith
  calc Real.exp (-(2 * (m : ℝ) * g))
      ≤ Real.exp (-(4 * (m : ℝ) * γ * Real.log 2)) := hstep1
    _ = (2 : ℝ) ^ (-(4 * (m : ℝ) * γ)) := hstep2
    _ = ((4 : ℝ) ^ m) ^ (-2 * γ) := hstep3
    _ ≤ (D : ℝ) ^ (-2 * γ) := hstep4

end

end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma levelCount_le (c : ℝ) (hc : 1 < c) (D : ℕ) :
    (levelCount c D : ℝ) ≤ (c + 1) * (padLevel D : ℝ) := by
  unfold levelCount
  have hm : (0 : ℝ) ≤ (padLevel D : ℝ) := by positivity
  have hm1 : (1 : ℝ) ≤ (padLevel D : ℝ) := by exact_mod_cast padLevel_pos D
  have hc0 : (0 : ℝ) ≤ c := le_of_lt (lt_trans zero_lt_one hc)
  have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ c * (padLevel D : ℝ) by positivity)
  have hle := Nat.le_ceil (c * (padLevel D : ℝ))
  nlinarith

lemma levelCount_lt (c : ℝ) (hc : 0 ≤ c) (D : ℕ) :
    (levelCount c D : ℝ) < c * (padLevel D : ℝ) + 1 := by
  unfold levelCount
  exact Nat.ceil_lt_add_one (by positivity)

lemma levelCount_ge (c : ℝ) (D : ℕ) :
    c * (padLevel D : ℝ) ≤ (levelCount c D : ℝ) := by
  unfold levelCount
  exact Nat.le_ceil _

end

end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma leafPoly_bound (c : ℝ) (hc : 1 < c) (D : ℕ) (hD : 2 ≤ D) :
    (levelCount c D : ℝ) ^ 2 * ((2 * padLevel D + 1 : ℕ) : ℝ) *
      ((padLevel D + 1 : ℕ) : ℝ) * ((levelCount c D + 1 : ℕ) : ℝ) ^ 2 ≤
    (6 * (c + 1) ^ 2 * (c + 2) ^ 2 * (3 / (2 * Real.log 2)) ^ 6) *
      (Real.log (D : ℝ)) ^ 6 := by
  set m : ℕ := padLevel D with hmdef
  set L : ℕ := levelCount c D with hLdef
  have hm1 : 1 ≤ m := padLevel_pos D
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hLle : (L : ℝ) ≤ (c + 1) * (m : ℝ) := by
    rw [hLdef, hmdef]
    exact levelCount_le c hc D
  have hLlt : (L : ℝ) < c * (m : ℝ) + 1 := by
    rw [hLdef, hmdef]
    exact levelCount_lt c (le_of_lt (lt_trans zero_lt_one hc)) D
  have hL1le : ((L + 1 : ℕ) : ℝ) ≤ (c + 2) * (m : ℝ) := by
    push_cast
    nlinarith
  have h2m1 : ((2 * m + 1 : ℕ) : ℝ) ≤ 3 * (m : ℝ) := by
    push_cast
    nlinarith
  have hm1le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    push_cast
    nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogD : Real.log 2 ≤ Real.log (D : ℝ) := by
    apply Real.log_le_log (by norm_num)
    exact_mod_cast hD
  have hmlog : (m : ℝ) ≤ (3 / (2 * Real.log 2)) * Real.log (D : ℝ) := by
    have h := padLevel_le_log D hD
    rw [← hmdef] at h
    have h1 : 1 ≤ Real.log (D : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      linarith
    have h2 : Real.log (D : ℝ) / (2 * Real.log 2) + 1 ≤
        (3 / (2 * Real.log 2)) * Real.log (D : ℝ) := by
      have hlogDpos : 0 < Real.log (D : ℝ) :=
        lt_of_lt_of_le (Real.log_pos (by norm_num)) hlogD
      field_simp
      nlinarith
    linarith
  have hP : (L : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
      ((L + 1 : ℕ) : ℝ) ^ 2 ≤ 6 * (c + 1) ^ 2 * (c + 2) ^ 2 * (m : ℝ) ^ 6 := by
    have hL2 : (L : ℝ) ^ 2 ≤ ((c + 1) * (m : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hLle
    have hL12 : ((L + 1 : ℕ) : ℝ) ^ 2 ≤ ((c + 2) * (m : ℝ)) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hL1le
    have hAB : (L : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ≤
        ((c + 1) * (m : ℝ)) ^ 2 * (3 * (m : ℝ)) :=
      mul_le_mul hL2 h2m1 (by positivity) (by positivity)
    have hABC : (L : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ≤
        ((c + 1) * (m : ℝ)) ^ 2 * (3 * (m : ℝ)) * (2 * (m : ℝ)) :=
      mul_le_mul hAB hm1le (by positivity) (by positivity)
    have hABCD : (L : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
        ((L + 1 : ℕ) : ℝ) ^ 2 ≤
        ((c + 1) * (m : ℝ)) ^ 2 * (3 * (m : ℝ)) * (2 * (m : ℝ)) *
          ((c + 2) * (m : ℝ)) ^ 2 :=
      mul_le_mul hABC hL12 (by positivity) (by positivity)
    calc (L : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          ((L + 1 : ℕ) : ℝ) ^ 2
        ≤ ((c + 1) * (m : ℝ)) ^ 2 * (3 * (m : ℝ)) * (2 * (m : ℝ)) *
            ((c + 2) * (m : ℝ)) ^ 2 := hABCD
      _ = 6 * (c + 1) ^ 2 * (c + 2) ^ 2 * (m : ℝ) ^ 6 := by ring
  have hm6 : (m : ℝ) ^ 6 ≤ ((3 / (2 * Real.log 2)) * Real.log (D : ℝ)) ^ 6 := by
    apply pow_le_pow_left₀ (by positivity) hmlog
  calc (levelCount c D : ℝ) ^ 2 * ((2 * padLevel D + 1 : ℕ) : ℝ) *
        ((padLevel D + 1 : ℕ) : ℝ) * ((levelCount c D + 1 : ℕ) : ℝ) ^ 2
      = (L : ℝ) ^ 2 * ((2 * m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
          ((L + 1 : ℕ) : ℝ) ^ 2 := by rw [hLdef, hmdef]
    _ ≤ 6 * (c + 1) ^ 2 * (c + 2) ^ 2 * (m : ℝ) ^ 6 := hP
    _ ≤ 6 * (c + 1) ^ 2 * (c + 2) ^ 2 *
          ((3 / (2 * Real.log 2)) * Real.log (D : ℝ)) ^ 6 := by
        have h6nn : 0 ≤ (m : ℝ) ^ 6 := by positivity
        have hcpos : 0 ≤ 6 * (c + 1) ^ 2 * (c + 2) ^ 2 := by positivity
        nlinarith [hm6, h6nn, hcpos]
    _ = (6 * (c + 1) ^ 2 * (c + 2) ^ 2 * (3 / (2 * Real.log 2)) ^ 6) *
          (Real.log (D : ℝ)) ^ 6 := by
        rw [mul_pow]
        ring

end

end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

lemma log_pow_six_le (D : ℕ) (hD : 2 ≤ D) {γ : ℝ} (hγ : 0 < γ) :
    (Real.log (D : ℝ)) ^ 6 ≤ (6 / γ) ^ 6 * (D : ℝ) ^ γ := by
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hlog_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  have hε : (0 : ℝ) < γ / 6 := by positivity
  have h := Real.log_le_rpow_div (le_of_lt hDpos) hε
  have h' : Real.log (D : ℝ) ≤ (6 / γ) * (D : ℝ) ^ (γ / 6) := by
    calc Real.log (D : ℝ) ≤ (D : ℝ) ^ (γ / 6) / (γ / 6) := h
      _ = (6 / γ) * (D : ℝ) ^ (γ / 6) := by field_simp
  have h6 := pow_le_pow_left₀ hlog_nonneg h' 6
  calc (Real.log (D : ℝ)) ^ 6 ≤ ((6 / γ) * (D : ℝ) ^ (γ / 6)) ^ 6 := h6
    _ = (6 / γ) ^ 6 * ((D : ℝ) ^ (γ / 6)) ^ 6 := by rw [mul_pow]
    _ = (6 / γ) ^ 6 * (D : ℝ) ^ γ := by
        have hpow : ((D : ℝ) ^ (γ / 6)) ^ 6 = (D : ℝ) ^ γ := by
          rw [← Real.rpow_mul_natCast (le_of_lt hDpos) (γ / 6) 6]
          congr 1
          ring
        rw [hpow]

end

end OpenProblems.QEDM032

namespace OpenProblems.QEDM032

noncomputable section

theorem leaf_solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      leafOps c y x.N x.D ≤ C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
  set Cpoly : ℝ := 6 * (c + 1) ^ 2 * (c + 2) ^ 2 * (3 / (2 * Real.log 2)) ^ 6 with hCpoly
  set Cbig : ℝ := Cpoly * (6 / γ) ^ 6 with hCbig
  set C1 : ℝ := (levelCount c 1 : ℝ) ^ 2 * ((2 * padLevel 1 + 1 : ℕ) : ℝ) *
    ((padLevel 1 + 1 : ℕ) : ℝ) * ((levelCount c 1 + 1 : ℕ) : ℝ) ^ 2 with hC1
  refine ⟨max C1 Cbig, by positivity, fun K x => ?_⟩
  have hD1 : 1 ≤ x.D := x.hD.1
  have hg : 0 < gExp c y := by
    unfold gExp
    have hmax : max (f y) (b c y) < 0 := max_lt hf hb
    linarith
  have hg2 : 2 * γ * Real.log 2 < gExp c y := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h := hγg
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)] at h
    unfold gExp
    nlinarith
  have hDpos : (0 : ℝ) < (x.D : ℝ) := by exact_mod_cast (by omega : 0 < x.D)
  have hm : 0 < padLevel x.D := padLevel_pos x.D
  have hDm : x.D ≤ 4 ^ padLevel x.D := le_pow_padLevel x.D
  have hexp : Real.exp (-(2 * (padLevel x.D : ℝ) * gExp c y)) ≤ (x.D : ℝ) ^ (-2 * γ) :=
    exp_bound hm hγ hg2 hD1 hDm
  have hN2 : 0 ≤ (x.N : ℝ) ^ 2 := by positivity
  have hCpoly_nn : 0 ≤ Cpoly := by rw [hCpoly]; positivity
  have hCbig_nn : 0 ≤ Cbig := by rw [hCbig]; positivity
  by_cases hDeq : x.D = 1
  · rw [hDeq]
    have hpad : padLevel 1 = 1 := by unfold padLevel; norm_num
    have hL : levelCount c 1 = ⌈c⌉₊ := by unfold levelCount; rw [hpad]; norm_num
    have hexp1 : Real.exp (-(2 * (padLevel 1 : ℝ) * gExp c y)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : (0 : ℝ) < (padLevel 1 : ℝ) := by exact_mod_cast padLevel_pos 1
      nlinarith
    have hleaf : leafOps c y x.N 1 ≤ C1 * (x.N : ℝ) ^ 2 := by
      unfold leafOps
      rw [hC1, hpad, hL]
      rw [hpad] at hexp1
      have hmono := mul_le_mul_of_nonneg_left hexp1
        (by positivity : (0 : ℝ) ≤ (⌈c⌉₊ : ℝ) ^ 2 * ((2 * 1 + 1 : ℕ) : ℝ) * ((1 + 1 : ℕ) : ℝ) *
          ((⌈c⌉₊ + 1 : ℕ) : ℝ) ^ 2 * (x.N : ℝ) ^ 2)
      simpa [mul_assoc] using hmono
    have hC1_le : C1 ≤ max C1 Cbig := le_max_left _ _
    have hRHS : C1 * (x.N : ℝ) ^ 2 ≤ max C1 Cbig * ((x.N : ℝ) ^ 2 / (1 : ℝ) ^ γ + 1) := by
      have hN2le : (x.N : ℝ) ^ 2 ≤ (x.N : ℝ) ^ 2 / (1 : ℝ) ^ γ + 1 := by
        rw [Real.one_rpow, div_one]
        linarith
      have hmaxnn : 0 ≤ max C1 Cbig := le_trans (by rw [hC1]; positivity) hC1_le
      nlinarith [hN2, hmaxnn]
    exact le_trans hleaf (by simpa using hRHS)
  · have hD2 : 2 ≤ x.D := by omega
    have hP := leafPoly_bound c hc x.D hD2
    have hlog := log_pow_six_le x.D hD2 hγ
    have hP2 : (levelCount c x.D : ℝ) ^ 2 * ((2 * padLevel x.D + 1 : ℕ) : ℝ) *
        ((padLevel x.D + 1 : ℕ) : ℝ) * ((levelCount c x.D + 1 : ℕ) : ℝ) ^ 2 ≤
        Cbig * (x.D : ℝ) ^ γ := by
      calc (levelCount c x.D : ℝ) ^ 2 * ((2 * padLevel x.D + 1 : ℕ) : ℝ) *
            ((padLevel x.D + 1 : ℕ) : ℝ) * ((levelCount c x.D + 1 : ℕ) : ℝ) ^ 2
          ≤ Cpoly * (Real.log (x.D : ℝ)) ^ 6 := hP
        _ ≤ Cpoly * ((6 / γ) ^ 6 * (x.D : ℝ) ^ γ) := by
            exact mul_le_mul_of_nonneg_left hlog hCpoly_nn
        _ = Cbig * (x.D : ℝ) ^ γ := by rw [hCbig]; ring
    have hDpow_nonneg : 0 ≤ (x.D : ℝ) ^ (-2 * γ) := by positivity
    have hleaf_le : leafOps c y x.N x.D ≤ Cbig * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-γ) := by
      set P : ℝ := (levelCount c x.D : ℝ) ^ 2 * ((2 * padLevel x.D + 1 : ℕ) : ℝ) *
        ((padLevel x.D + 1 : ℕ) : ℝ) * ((levelCount c x.D + 1 : ℕ) : ℝ) ^ 2 with hPdef
      have hPnn : 0 ≤ P := by rw [hPdef]; positivity
      have hstep1 : P * (x.N : ℝ) ^ 2 * Real.exp (-(2 * (padLevel x.D : ℝ) * gExp c y)) ≤
          P * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-2 * γ) := by
        apply mul_le_mul_of_nonneg_left hexp
        positivity
      have hstep2 : P * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-2 * γ) ≤
          (Cbig * (x.D : ℝ) ^ γ) * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-2 * γ) := by
        have hP2' : P ≤ Cbig * (x.D : ℝ) ^ γ := by rw [hPdef]; exact hP2
        gcongr
      have hpow : (x.D : ℝ) ^ γ * (x.D : ℝ) ^ (-2 * γ) = (x.D : ℝ) ^ (-γ) := by
        rw [← Real.rpow_add hDpos]
        congr 1
        ring
      calc P * (x.N : ℝ) ^ 2 * Real.exp (-(2 * (padLevel x.D : ℝ) * gExp c y))
          ≤ P * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-2 * γ) := hstep1
        _ ≤ (Cbig * (x.D : ℝ) ^ γ) * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-2 * γ) := hstep2
        _ = Cbig * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-γ) := by
            calc (Cbig * (x.D : ℝ) ^ γ) * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-2 * γ)
                = Cbig * (x.N : ℝ) ^ 2 * ((x.D : ℝ) ^ γ * (x.D : ℝ) ^ (-2 * γ)) := by ring
              _ = Cbig * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-γ) := by rw [hpow]
    have hCbig_le : Cbig ≤ max C1 Cbig := le_max_right _ _
    have hfinal : Cbig * (x.N : ℝ) ^ 2 * (x.D : ℝ) ^ (-γ) ≤
        max C1 Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by
      have hneg : (x.D : ℝ) ^ (-γ) = 1 / (x.D : ℝ) ^ γ := by
        rw [Real.rpow_neg (le_of_lt hDpos)]
        ring
      have hT : 0 ≤ (x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ := by positivity
      have hmaxnn : 0 ≤ max C1 Cbig := le_trans hCbig_nn hCbig_le
      rw [hneg]
      have hEq : Cbig * (x.N : ℝ) ^ 2 * (1 / (x.D : ℝ) ^ γ) =
          Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by ring
      rw [hEq]
      have h1 : Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) ≤
          max C1 Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) := by gcongr
      have h2 : max C1 Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ) ≤
          max C1 Cbig * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) := by gcongr; linarith
      linarith
    exact le_trans hleaf_le hfinal

end

end OpenProblems.QEDM032

open OpenProblems.QEDM032

/-- QED-M032: the leaf-count bound for the pruned five-term recursion. -/
theorem solution (ε c y γ : ℝ) (hε : 0 < ε) (hc : 1 < c)
    (hy0 : 0 < y) (hy1 : y < 1) (hf : f y < 0) (hb : b c y < 0) (hγ : 0 < γ)
    (hγg : γ < -(max (f y) (b c y)) / (2 * Real.log 2))
    (hγε : A c + γ * Real.log 2 < Real.log 2 / ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : ℕ) (x : ThinInst ε K),
      leafOps c y x.N x.D ≤ C * ((x.N : ℝ) ^ 2 / (x.D : ℝ) ^ γ + 1) :=
  leaf_solution ε c y γ hε hc hy0 hy1 hf hb hγ hγg hγε
