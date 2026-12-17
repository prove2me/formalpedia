-- Prove2me | solution 1 for Young.Hybrid.theorem16_prime_prime_prim
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T18:20:08.006035+00:00
-- url     : https://prove2.me/submissions/1fa5d3cf-104b-4153-82bd-81606264dac4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_29.hex_c2.Def_Young_Hybrid_MainAssembly
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_83.hex_e8.Def_Young_Hybrid_MainOm
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_8f.hex_1a.Def_Young_Hybrid_SInftyBox
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_c1.hex_04.Def_Young_Hybrid_Thm16Final
import Definitions.hex_1a.hex_1c.Def_Young_Hybrid_Thm16Smooth
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_9d.hex_47.Thm_Young_Hybrid_YWeight_continuous
import Theorems.hex_ce.hex_fc.Thm_Young_Hybrid_exists_smooth_core
import Theorems.hex_b1.hex_53.Thm_Young_Hybrid_exists_yWeight
import Theorems.hex_17.hex_4f.Thm_Young_Hybrid_le_prod_facts
import Theorems.hex_98.hex_78.Thm_Young_Hybrid_main_final_arith
import Theorems.hex_8f.hex_98.Thm_Young_Hybrid_natLog_floor_le
import Theorems.hex_d3.hex_67.Thm_Young_Hybrid_rpow_mono_exp
import Theorems.hex_43.hex_b1.Thm_Young_Hybrid_trivial_bound
import Theorems.hex_a1.hex_aa.Thm_Young_Hybrid_trivial_case_le
import Theorems.hex_75.hex_f7.Thm_Young_Hybrid_youngBound2_of_smooth
import Theorems.hex_d3.hex_49.Thm_Young_Hybrid_youngBound_mono
import Theorems.hex_76.hex_8d.Thm_Young_Hybrid_youngBound_prim_of_two
import Theorems.hex_24.hex_30.Thm_Young_Hybrid_youngBound_shift_T_up
import Theorems.hex_e1.hex_9c.Thm_Young_Hybrid_youngSum_le_all
import Mathlib

/-!
# Young's Theorem 1.6, assembled

* `Theorem16''`: Theorem 1.6 in the range `N ≤ Q²kT`, with the `ε`-window of `\bar{Δ'}` taken
  as `W = (QkTN)^ε` (`DeltaPrimeWin`). Young's proof inflates `R` and `U` by `(QkTN)^{O(ε)}`,
  which this window absorbs; the window `(Q₀²kTN)^ε` of `Theorem16'` (with `Q₀ = N/(kQT)`) can
  be smaller than `1` and then says nothing.
* `theorem16''_prim`: **Theorem 1.6 for primitive `θ`**, from the smooth bound
  `exists_smooth_core`, with the edge cases (small `QkTN`, `Y > Q/4`, `T < 2`) done separately.
* `h1_caseI''`, `theorem11_of_prim''`: the bootstrap with `Theorem16''`, so Theorem 1.1 follows
  from Theorem 1.5 (`Theorem15' primΘ`) alone: `theorem11_of_theorem15'`.
-/

open Finset Real

namespace Young.Hybrid

variable {Θ : ThetaSel}





theorem youngSum_allΘ (Q : ℝ) (k : ℕ) (T N : ℝ) (α : ℕ × ℕ → ℂ) :
    youngSum allΘ Q k T N α = youngSumAll Q k T N α := by
  unfold youngSum youngSumAll lamΘ allΘ
  simp

theorem youngBound_of_all {Q : ℝ} {k : ℕ} {T N D : ℝ} (h : YoungBound allΘ Q k T N D) :
    YoungBound Θ Q k T N D := fun α ↦
  (youngSum_le_all Θ Q k T N α).trans ((youngSum_allΘ Q k T N α).symm.le.trans (h α))

theorem YWeight.exists_bound (w : YWeight) : ∃ Bw : ℝ, ∀ x, w.w x ≤ Bw := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 / 4 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    w.continuous.continuousOn
  refine ⟨max B 0, fun x ↦ ?_⟩
  by_cases hx : w.w x = 0
  · rw [hx]; exact le_max_right _ _
  · obtain ⟨h1, h2⟩ := w.supp x hx
    have := hB x ⟨h1.le, h2.le⟩
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))







/-! ### Theorem 1.6 -/



/-! ### The bootstrap with `Theorem16''` -/











end Young.Hybrid



open Finset Real
open Young
open Young.Hybrid
variable {Θ : ThetaSel}

set_option maxHeartbeats 1600000 in
/-- **Young's Theorem 1.6** for primitive `θ` (the case Young's Section 5 treats). -/
theorem solution : Theorem16'' primΘ := by
  intro ε hε
  set η := min (ε / 50) (1 / 2) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη50 : 50 * η ≤ ε := by have := min_le_left (ε / 50) (1 / 2); linarith
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  set n := ⌈41 / η⌉₊ + 1 with hn
  have hnη : 41 ≤ (n : ℝ) * η := by
    have h1 : 41 / η ≤ ⌈41 / η⌉₊ := Nat.le_ceil _
    have h2 : (n : ℝ) = ⌈41 / η⌉₊ + 1 := by rw [hn]; push_cast; ring
    have h3 : 41 / η * η = 41 := by field_simp
    have h4 : 41 / η * η ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    linarith
  obtain ⟨w⟩ := exists_yWeight
  obtain ⟨Bw, hBw⟩ := w.exists_bound
  obtain ⟨C₀, hC₀, hcore⟩ := exists_smooth_core w Bw hBw hη hη1 n
  set c := (2 / η + 1) ^ 2 with hc
  set K := (2 : ℝ) ^ 15 with hK
  set Ct := 49600 * K ^ (10 / ε) with hCt
  set Cm := 4 * C₀ * c * (4 ^ 21 + 1) with hCm
  have hCt0 : 0 ≤ Ct := by positivity
  have hCm0 : 0 ≤ Cm := by positivity
  refine ⟨Ct + 1 + Cm, by positivity, ?_⟩
  intro Q T N k hQ hk hT hN hNA D hD hW
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hZ1, hQZ, hkZ, hTZ, hNZ⟩ := le_prod_facts hQ hk hT hN
  set Z := Q * k * T * N with hZ
  set A := Q ^ 2 * k * T with hA
  have hA1 : 1 ≤ A := by
    have := one_le_pow₀ (n := 2) hQ
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hk') hT
  have hAND : 0 ≤ A / N * D := by positivity
  have hS1 : 1 ≤ A + A / N * D := by linarith
  have hZε : 1 ≤ Z ^ ε := Real.one_le_rpow hZ1 hε.le
  have hCbig : ∀ x : ℝ, x ≤ Ct + 1 + Cm → x ≤ (Ct + 1 + Cm) * Z ^ ε * (A + A / N * D) := by
    intro x hx
    have h1 : (Ct + 1 + Cm) * 1 ≤ (Ct + 1 + Cm) * Z ^ ε :=
      mul_le_mul_of_nonneg_left hZε (by positivity)
    have h2 : (Ct + 1 + Cm) * Z ^ ε * 1 ≤ (Ct + 1 + Cm) * Z ^ ε * (A + A / N * D) :=
      mul_le_mul_of_nonneg_left hS1 (by positivity)
    linarith
  set V := Z ^ η with hV
  have hV1 : 1 ≤ V := Real.one_le_rpow hZ1 hη.le
  set Y₀ := N / (k * Q * T) with hY₀
  have hY₀0 : 0 ≤ Y₀ := by positivity
  have hY₀Q : Y₀ ≤ Q := by
    rw [hY₀, div_le_iff₀ (by positivity)]
    have : Q * (k * Q * T) = A := by rw [hA]; ring
    linarith
  by_cases htriv : (2 : ℝ) ^ 15 * V ^ 2 ≤ Z ^ ε
  swap
  · -- `QkTN` is bounded: the trivial bound
    have hlt : Z ^ (ε / 2) ≤ K := by
      have e : Z ^ (ε / 2) * V ^ 2 ≤ Z ^ ε := by
        rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
          ← Real.rpow_add (by linarith)]
        exact rpow_mono_exp hZ1 (by push_cast; linarith)
      by_contra hc'
      push_neg at hc'
      have : K * V ^ 2 ≤ Z ^ (ε / 2) * V ^ 2 :=
        mul_le_mul_of_nonneg_right hc'.le (by positivity)
      exact htriv (by rw [← hK]; linarith)
    refine youngBound_mono (trivial_bound hQ hk hT hN) ?_
    exact hCbig _ ((trivial_case_le hQ hk hT hN hε hlt).trans (by linarith))
  have hWin1 : 1 ≤ Z ^ ε := hZε
  by_cases hbig : 256 * Y₀ * V ≤ Q / 4
  swap
  · -- `Y > Q/4`: `Q` lies in the window, and `Δ'(Q, k, T, N) ≤ D` bounds `Δ(Q, k, T, N)`
    push_neg at hbig
    have hQW : Q ≤ Y₀ * Z ^ ε := by
      have h1 : 1024 * V ≤ 2 ^ 15 * V ^ 2 := by nlinarith
      have h2 : Y₀ * (1024 * V) ≤ Y₀ * Z ^ ε :=
        mul_le_mul_of_nonneg_left (h1.trans htriv) hY₀0
      linarith
    have hDP := hW Q T N hY₀Q hQW le_rfl (le_mul_of_one_le_right (by linarith) hWin1) le_rfl
      (le_mul_of_one_le_right (by linarith) hWin1)
    have hY := hDP 1 Q T 1 k le_rfl hQ hT le_rfl hk (le_of_eq (by ring)) le_rfl
    rw [div_one, div_one] at hY
    refine youngBound_mono (youngBound_of_all hY) ?_
    have hAN : 1 ≤ A / N := by rw [le_div_iff₀ (by linarith)]; linarith
    have hDle : D ≤ A / N * D := le_mul_of_one_le_left hD hAN
    have h1 : D ≤ 1 * 1 * (A + A / N * D) := by linarith
    calc D ≤ 1 * 1 * (A + A / N * D) := h1
      _ ≤ (Ct + 1 + Cm) * Z ^ ε * (A + A / N * D) := by gcongr; linarith
  -- the main case: run the smooth bound at `T' = max T 4`, then shift back to `T`
  set T' := max T 4 with hT'
  have hTT' : T ≤ T' := le_max_left _ _
  have hT'2 : 2 ≤ T' := le_trans (by norm_num) (le_max_right T 4)
  have hT'4 : T' ≤ 4 * T := max_le (by linarith) (by linarith)
  have hQkN : 0 ≤ Q * k * N := by positivity
  set Z' := Q * k * T' * N with hZ'
  have hZZ' : Z' ≤ 4 * Z := by
    have e1 : Z' = Q * k * N * T' := by rw [hZ']; ring
    have e2 : 4 * Z = Q * k * N * (4 * T) := by rw [hZ]; ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hT'4 hQkN
  have hZZ'1 : Z ≤ Z' := by
    have e1 : Z' = Q * k * N * T' := by rw [hZ']; ring
    have e2 : Z = Q * k * N * T := by rw [hZ]; ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_left hTT' hQkN
  have hZ'1 : 1 ≤ Z' := hZ1.trans hZZ'1
  set V' := Z' ^ η with hV'
  have h4η : (4 : ℝ) ^ η ≤ 2 := by
    calc (4 : ℝ) ^ η ≤ 4 ^ (1 / 2 : ℝ) := rpow_mono_exp (by norm_num) hη1
      _ = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        norm_num
  have hV'V : V' ≤ 2 * V := by
    calc V' ≤ (4 * Z) ^ η := Real.rpow_le_rpow (by linarith) hZZ' hη.le
      _ = 4 ^ η * V := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 2 * V := mul_le_mul_of_nonneg_right h4η (by linarith)
  have hV'1 : 1 ≤ V' := Real.one_le_rpow hZ'1 hη.le
  set Y₀' := N / (k * Q * T') with hY₀'
  have hY₀'0 : 0 ≤ Y₀' := by positivity
  have hY₀'Y : Y₀' ≤ Y₀ :=
    div_le_div_of_nonneg_left (by linarith) (by positivity)
      (mul_le_mul_of_nonneg_left hTT' (by positivity))
  have hY₀T : Y₀' * T' = Y₀ * T := by
    rw [hY₀', hY₀]; field_simp
  have hNA' : N ≤ Q ^ 2 * k * T' :=
    hNA.trans (mul_le_mul_of_nonneg_left hTT' (by positivity))
  have hYQ' : 128 * Y₀' * V' ≤ Q / 4 := by
    have : 128 * Y₀' * V' ≤ 128 * Y₀ * (2 * V) :=
      mul_le_mul (by linarith) hV'V (by linarith) (by positivity)
    linarith
  -- the window gives `Δ'` at `R₀ = 2^15 Y₀ V²`
  set R₀ := 2 ^ 15 * Y₀ * V ^ 2 with hR₀
  have hR₀1 : Y₀ ≤ R₀ := by
    have : 1 ≤ (2 : ℝ) ^ 15 * V ^ 2 := by nlinarith
    rw [hR₀]; nlinarith
  have hR₀2 : R₀ ≤ Y₀ * Z ^ ε := by
    have : R₀ = Y₀ * (2 ^ 15 * V ^ 2) := by rw [hR₀]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left htriv hY₀0
  have hDP := hW R₀ T N hR₀1 hR₀2 le_rfl (le_mul_of_one_le_right (by linarith) hWin1) le_rfl
    (le_mul_of_one_le_right (by linarith) hWin1)
  have hKc : 2 ^ 27 * Y₀' ^ 2 * k * T' * V' ^ 3 ≤ R₀ ^ 2 * k * T := by
    have e1 : 2 ^ 27 * Y₀' ^ 2 * k * T' * V' ^ 3 = 2 ^ 27 * (Y₀' * (Y₀' * T') * k) * V' ^ 3 := by
      ring
    have e2 : R₀ ^ 2 * k * T = 2 ^ 27 * (Y₀ * (Y₀ * T) * k) * (8 * V ^ 4) := by
      rw [hR₀]; ring
    rw [e1, e2, hY₀T]
    have h1 : Y₀' * (Y₀ * T) * k ≤ Y₀ * (Y₀ * T) * k := by gcongr
    have h2 : V' ^ 3 ≤ 8 * V ^ 4 := by
      have : V' ^ 3 ≤ (2 * V) ^ 3 := pow_le_pow_left₀ (by linarith) hV'V 3
      have h3 : V ^ 3 ≤ V ^ 4 := pow_le_pow_right₀ hV1 (by norm_num)
      nlinarith
    gcongr
  have hΔ : ∀ (X R U C : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ C → 1 ≤ ℓ →
      X * R ^ 2 * ℓ * U ≤ 2 ^ 27 * Y₀' ^ 2 * k * T' * V' ^ 3 →
      X ≤ C → YoungBound allΘ R ℓ U (N / C) (D / X) :=
    fun X R U C ℓ hX hR hU hC hℓ hB hXC ↦ hDP X R U C ℓ hX hR hU hC hℓ (hB.trans hKc) hXC
  have hsm := hcore Q T' N k D hQ hk hT'2 hN hNA' hD hYQ' hΔ
  set L2 := ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ^ 2 with hL2
  set A' := Q ^ 2 * k * T' with hA'
  have hY2 := youngBound_prim_of_two hk (youngBound2_of_smooth w hk (by linarith) hsm)
  have hY := youngBound_shift_T_up (by linarith) hTT' (by positivity) hY2
  refine youngBound_mono hY ?_
  -- the arithmetic
  have hL2le : L2 ≤ c * V ^ 2 := by
    have h1 := natLog_floor_le hN hη
    have h2 : N ^ η ≤ V := Real.rpow_le_rpow (by linarith) hNZ hη.le
    have h3 : ((Nat.log 2 ⌊N⌋₊ + 1 : ℕ) : ℝ) ≤ (2 / η + 1) * V :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc L2 ≤ ((2 / η + 1) * V) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
      _ = c * V ^ 2 := by rw [hc]; ring
  have hP' : Z' ^ (40 * η) ≤ 4 ^ 20 * Z ^ (40 * η) := by
    calc Z' ^ (40 * η) ≤ (4 * Z) ^ (40 * η) := Real.rpow_le_rpow (by linarith) hZZ' (by positivity)
      _ = 4 ^ (40 * η) * Z ^ (40 * η) := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 4 ^ ((20 : ℕ) : ℝ) * Z ^ (40 * η) := by
          gcongr
          · norm_num
          · push_cast; linarith
      _ = 4 ^ 20 * Z ^ (40 * η) := by rw [Real.rpow_natCast]
  have hRle : Z' ^ 41 / V' ^ n ≤ 1 := by
    rw [div_le_one (by positivity)]
    calc Z' ^ 41 = Z' ^ ((41 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
      _ ≤ Z' ^ ((n : ℝ) * η) := rpow_mono_exp hZ'1 (by push_cast; linarith)
      _ = V' ^ n := by rw [hV', ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm]
  have hEP : V ^ 2 * Z ^ (40 * η) ≤ Z ^ ε := by
    rw [hV, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), ← Real.rpow_add (by linarith)]
    exact rpow_mono_exp hZ1 (by push_cast; linarith)
  have hA'le : A' ≤ 4 * A := by
    have : 4 * A = Q ^ 2 * k * (4 * T) := by rw [hA]; ring
    rw [this, hA']; exact mul_le_mul_of_nonneg_left hT'4 (by positivity)
  have hfin := main_final_arith (P := Z ^ (40 * η)) (F := Z ^ ε) (N := N) (D := D) hC₀
    (by positivity : (0 : ℝ) ≤ c) hL2le hP' (by positivity)
    (Real.one_le_rpow hZ1 (by positivity)) hRle (by positivity) hEP hA'le (by positivity) hA1
    (by linarith) hD (by positivity)
  refine hfin.trans ?_
  rw [← hCm]
  gcongr
  linarith
