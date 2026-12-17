-- Prove2me | solution 1 for Young.Hybrid.exists_piece_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:28:50.990563+00:00
-- url     : https://prove2.me/submissions/80b63477-a8b4-42b8-b029-a65a64608925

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
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_30.hex_e3.Thm_Young_Hybrid_div_totient_le_rpow
import Theorems.hex_24.hex_82.Thm_Young_Hybrid_exists_near_piece_le
import Theorems.hex_e4.hex_97.Thm_Young_Hybrid_mem_allPrim
import Theorems.hex_03.hex_12.Thm_Young_Hybrid_near_constraint
import Theorems.hex_22.hex_3d.Thm_Young_Hybrid_near_facts
import Theorems.hex_ca.hex_29.Thm_Young_Hybrid_norm_pieceP_far
import Theorems.hex_aa.hex_4e.Thm_Young_Hybrid_norm_pieceTerm_le
import Mathlib

/-!
# Counting the pieces of `H_∞` (blueprint, Prop. 5.5 Step 9)

For box-supported coefficients, a piece that is not far has `M ≍ M'` (the box size) and
`V ≪ M Λ` (`near_facts`).
-/

open Finset Complex
open scoped ComplexConjugate

namespace Young.Hybrid










theorem pieceP_eq_zero_of_large (w : YWeight) (Q T ε : ℝ) {k g d r₀ : ℕ} {j : ℕ}
    (hr : 4 * 2 ^ j / (k * Q) < (r₀ : ℝ)) (A : ℕ × ℕ → ℂ) (N : ℝ) (B₀ i : ℕ) (t : ℝ) :
    pieceP w Q T ε k g d r₀ A N B₀ i j t = 0 := by
  unfold pieceP
  refine sum_eq_zero fun x hx ↦ sum_eq_zero fun u _ ↦ sum_eq_zero fun v _ ↦ ?_
  have hx1 : (1 : ℝ) ≤ x.1 := by exact_mod_cast (mem_allPrim.1 hx).1.1
  have : ¬ (((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)) := by
    push_cast
    have : (r₀ : ℝ) ≤ r₀ * x.1 := le_mul_of_one_le_right (Nat.cast_nonneg _) hx1
    linarith
  have h' : ¬ ((∀ p, p.Prime → p ∣ r₀ → p ∣ k * g) ∧
      Nat.Coprime x.1 (k * g * ((u.1 * v.2) * (v.1 * u.2))) ∧
      ((r₀ * x.1 : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q)) := fun h ↦ this h.2.2
  rw [if_neg h']; ring







section bilin
open ArithmeticFunction
open scoped ArithmeticFunction.Moebius



end bilin

end Young.Hybrid



open Finset Complex
open scoped ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Each piece is near or far.** A uniform bound for one piece of `H_∞`, for box-supported
coefficients, given `Δ'`-type bounds `X Δ(R, ℓ, U, N) ≤ D₀` under the constraint `X R² ℓ U ≤ K_c`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (w : YWeight) (n : ℕ) :
    ∃ Cn Cf Kp : ℝ, 0 ≤ Cn ∧ 0 ≤ Cf ∧ 0 < Kp ∧ ∀ (T Bw : ℝ), 1 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Q : ℝ) (k g d r₀ : ℕ), 1 ≤ Q → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r₀ →
    ∀ (A : ℕ × ℕ → ℂ) (N n₁ n₂ : ℝ) (B₀ i j : ℕ) (t : ℝ), 0 < N → 0 < n₁ → 0 < n₂ →
    BoxSupp A n₁ n₂ → N ≤ 8 * (n₁ * n₂) → r₀ ≤ B₀ → 4 * 2 ^ j / (k * Q) ≤ B₀ →
    ∀ Λ Kc D₀ : ℝ, 0 < Λ → 0 ≤ D₀ →
    32768 * g * (n₁ * n₂) ^ 2 * (1024 * T * Λ ^ 2 + 1400 * Λ) / (k * Q ^ 2) ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤
      (Cn * ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * ((2 : ℝ) ^ j) ^ (3 * ε) *
          (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw *
          (Q ^ 2 * k * T * D₀ / (g * N)) +
        (#(allPrim B₀) : ℝ) * (Kp * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4)) *
          (Cf * T / T ^ n / Λ ^ n) * (#(pairs N) : ℝ)) * ∑ u ∈ pairs N, ‖A u‖ ^ 2 := by
  obtain ⟨Cn₀, hCn₀, hnear⟩ := exists_near_piece_le hε hε1
  obtain ⟨Cf, hCf, hfar⟩ := norm_pieceP_far w n
  obtain ⟨Kp, hKp, hterm⟩ := norm_pieceTerm_le hε hε1
  obtain ⟨K₁, hK₁, hφ⟩ := div_totient_le_rpow hε hε1
  refine ⟨16 * K₁ * Cn₀, Cf, Kp, by positivity, hCf, hKp, ?_⟩
  intro T Bw hT hB Q k g d r₀ hQ hk hd hg hr₀ A N n₁ n₂ B₀ i j t hN n₁0 n₂0 hA hNM hrB hjB
    Λ Kc D₀ hΛ hD₀ hKc hΔ
  have hT0 : 0 < T := by linarith
  have hQ0 : 0 < Q := by linarith
  have hBw : 0 ≤ Bw := (w.nonneg 0).trans (hB 0)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr' : (1 : ℝ) ≤ r₀ := by exact_mod_cast hr₀
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdg : (d : ℝ) ≤ g := by exact_mod_cast Nat.le_of_dvd (by omega) hd
  set S := ∑ u ∈ pairs N, ‖A u‖ ^ 2 with hS
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ by positivity
  set Kt := Kp * (Q * k) * (1 + k * r₀ * B₀ * Q) * B₀ * (k * g * N ^ 4) with hKt
  have hKt0 : 0 ≤ Kt := by
    rw [hKt]; lift Q to NNReal using hQ0.le; lift N to NNReal using hN.le; positivity
  set Enear := 16 * K₁ * Cn₀ * ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) * (((g * k * B₀ : ℕ) : ℝ)) ^ ε *
    ((2 : ℝ) ^ j) ^ (3 * ε) * (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) * (1 + ‖(ε : ℂ) + t * I‖) ^ 4 * Bw *
    (Q ^ 2 * k * T * D₀ / (g * N)) with hEnear
  set Efar := (#(allPrim B₀) : ℝ) * Kt * (Cf * T / T ^ n / Λ ^ n) * (#(pairs N) : ℝ) with hEfar
  have hEn0 : 0 ≤ Enear := by
    rw [hEnear]; lift Q to NNReal using hQ0.le; lift N to NNReal using hN.le
    lift T to NNReal using hT0.le; lift Bw to NNReal using hBw; lift D₀ to NNReal using hD₀
    lift Cn₀ to NNReal using hCn₀; positivity
  have hEf0 : 0 ≤ Efar := by
    rw [hEfar]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hKt0)
      (div_nonneg (div_nonneg (mul_nonneg hCf hT0.le) (pow_nonneg hT0.le _))
        (pow_nonneg hΛ.le _))) (by positivity)
  suffices h : ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤ Enear * S ∨
      ‖pieceP w Q T ε k g d r₀ A N B₀ i j t‖ ≤ Efar * S by
    rcases h with h | h
    · exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hEf0) hS0)
    · exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hEn0) hS0)
  by_cases hF : ∀ u ∈ pairs N, ∀ v ∈ pairs N, A u ≠ 0 → A v ≠ 0 → v.1 * u.2 < u.1 * v.2 →
      omega0 (2 * ((u.1 * v.2 - v.1 * u.2 : ℕ) : ℝ) / 2 ^ j) ≠ 0 →
      omega0 (2 * ((v.1 * u.2 : ℕ) : ℝ) / 2 ^ i) ≠ 0 → Λ < |logRatio u v|
  · right
    have h := hfar Q T ε k g d r₀ A N B₀ i j t Λ Kt hT0 hΛ hKt0
      (fun x hx u hu v hv ↦ hterm Q k g d r₀ j t N B₀ hQ hk hg hr₀ x hx u hu v hv) hF
    refine h.trans (le_of_eq ?_)
    rw [hEfar]; ring
  left
  push_neg at hF
  obtain ⟨u, hu, v, hv, hAu, hAv, hlt, hj, hi, hlog⟩ := hF
  obtain ⟨hM1, hM2, hV1, hV12, hVΛ⟩ := near_facts n₁0 n₂0 hA hAu hAv hlt hj hi hlog
  set M : ℝ := 2 ^ i / 2 with hM
  set V : ℝ := 2 ^ j / 2 with hV
  have hM0 : 0 < M := by positivity
  have hV0 : 0 < V := by positivity
  by_cases hr : 4 * 2 ^ j / (k * Q) < (r₀ : ℝ)
  · rw [pieceP_eq_zero_of_large w Q T ε hr, norm_zero]
    exact mul_nonneg hEn0 hS0
  push_neg at hr
  set Mc : ℕ := ⌊4 * 2 ^ j / (k * Q * r₀)⌋₊ with hMcdef
  have hkQr : (0 : ℝ) < k * Q * r₀ := by positivity
  have hMc1 : 1 ≤ Mc := by
    rw [hMcdef]
    refine Nat.le_floor ?_
    rw [Nat.cast_one, le_div_iff₀ hkQr, one_mul]
    rw [le_div_iff₀ (by positivity)] at hr
    linarith
  have hMcle : (Mc : ℝ) ≤ 4 * 2 ^ j / (k * Q * r₀) := Nat.floor_le (by positivity)
  have hMcV : (Mc : ℝ) ≤ 8 * V / (k * Q * r₀) := by
    rw [hV]; convert hMcle using 2; ring
  have hMcB : Mc ≤ B₀ := by
    have : (Mc : ℝ) ≤ B₀ := by
      refine hMcle.trans (le_trans ?_ hjB)
      rw [div_le_div_iff₀ hkQr (by positivity)]
      have : (4 * 2 ^ j : ℝ) * (k * Q) ≤ 4 * 2 ^ j * (k * Q * r₀) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hr') (by positivity)
      linarith
    exact_mod_cast this
  have hMc' : ∀ c : ℕ, ((r₀ * c : ℕ) : ℝ) ≤ 4 * 2 ^ j / (k * Q) → c ≤ Mc := by
    intro c hc
    rw [hMcdef]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hkQr]
    rw [le_div_iff₀ (by positivity)] at hc
    push_cast at hc
    linarith
  set sb : ℝ := 4 * T + 2 * Real.pi + 2 * Real.pi * (M / V) with hsb
  have hs4 : 4 * T ≤ sb := by
    have : 0 ≤ 2 * Real.pi * (M / V) := by positivity
    have := Real.pi_pos
    linarith
  have hsc : 2 * Real.pi / min (V / M) 1 ≤ sb := by
    have hpi := Real.pi_pos
    rcases le_total (V / M) 1 with h | h
    · rw [min_eq_left h, div_div_eq_mul_div, mul_div_assoc]
      have : 0 ≤ 4 * T + 2 * Real.pi := by positivity
      linarith
    · rw [min_eq_right h, div_one]
      have : 0 ≤ 2 * Real.pi * (M / V) := by positivity
      linarith
  have hsb1 : 1 ≤ 2 * sb := by linarith
  set D : ℝ := D₀ / ((g : ℝ) / d) with hD
  have hD0 : 0 ≤ D := by positivity
  have hY : ∀ b : ℕ, b < Nat.clog 2 Mc + 1 → YoungBound allΘ (2 ^ b) (d * k * r₀) (2 * sb) N D := by
    intro b hb
    refine hΔ _ _ _ _ (by rw [le_div_iff₀ (by positivity)]; linarith) (one_le_pow₀ (by norm_num))
      hsb1 (Nat.mul_pos (Nat.mul_pos hd1 hk) hr₀) (div_le_self (by positivity) hd') ?_
    refine le_trans ?_ hKc
    have := near_constraint (g := g) hd1 hk hr₀ hQ hT hΛ.le hM0 hV0 hMc1 hMcV hb hV12 hVΛ hM2
    exact this
  have hb := hnear w T Bw hT0 hB Q k g d r₀ hQ hk hd (by omega) hr₀ A N B₀ i j Mc t hN.le hMcB hMc'
    sb D hD0 hs4 hsc hY
  refine hb.trans ?_
  -- the size computation
  set ℓ : ℕ := d * k * r₀ with hℓ
  have hℓ0 : ℓ ≠ 0 := by positivity
  have hφ0 : (0 : ℝ) < ℓ.totient := Nat.cast_pos.2 (Nat.totient_pos.2 (by omega))
  have hℓφ := hφ ℓ hℓ0
  have hℓB : (ℓ : ℝ) ^ ε ≤ (((g * k * B₀ : ℕ) : ℝ)) ^ ε := by
    refine Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hε.le
    rw [hℓ]; push_cast
    have : (r₀ : ℝ) ≤ B₀ := by exact_mod_cast hrB
    gcongr
  have hclog : ((Nat.clog 2 Mc + 1 : ℕ) : ℝ) ≤ ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.clog_mono_right 2 hMcB)
  have hVj : V ^ (3 * ε) ≤ ((2 : ℝ) ^ j) ^ (3 * ε) :=
    Real.rpow_le_rpow hV0.le (by rw [hV]; linarith [(by positivity : (0 : ℝ) < 2 ^ j)])
      (by positivity)
  have hmin : V ^ (3 * ε - 1) * min (V / M) 1 ≤ V ^ (3 * ε) * (16 / N) := by
    calc V ^ (3 * ε - 1) * min (V / M) 1 ≤ V ^ (3 * ε - 1) * (V / M) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = V ^ (3 * ε) / M := by
          rw [Real.rpow_sub_one hV0.ne']; field_simp
      _ ≤ V ^ (3 * ε) * (16 / N) := by
          rw [div_eq_mul_one_div]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_div_iff₀ hM0 hN]
          linarith
  -- `φ(ℓ)⁻¹ (Q² k² r₀) D = (ℓ/φ(ℓ)) Q² k D₀ / g`
  have hcore : (ℓ.totient : ℝ)⁻¹ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * D =
      ((ℓ : ℝ) / ℓ.totient) * (Q ^ 2 * k * D₀ / g) := by
    rw [hD, hℓ]; push_cast; field_simp
  have hcore' : ((ℓ : ℝ) / ℓ.totient) * (Q ^ 2 * k * D₀ / g) ≤
      K₁ * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * (Q ^ 2 * k * D₀ / g) := by
    refine mul_le_mul_of_nonneg_right (hℓφ.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hℓB (by linarith)
  set Z := (1 + ‖(ε : ℂ) + t * I‖) ^ 4 with hZ
  set P := (((k * g : ℕ) : ℝ) * N) ^ (3 * ε) with hP
  have hZ0 : 0 ≤ Z := by positivity
  have hP0 : 0 ≤ P := by positivity
  calc ((Nat.clog 2 Mc + 1 : ℕ) : ℝ) * ((ℓ.totient : ℝ)⁻¹ * ((Q ^ 2 * (k : ℝ) ^ 2 * r₀) *
        V ^ (3 * ε - 1) * (Cn₀ * Z * Bw * (T * min (V / M) 1) * D))) * P * S
      = ((Nat.clog 2 Mc + 1 : ℕ) : ℝ) * (Cn₀ * Z * Bw * T * P * S) *
          (((ℓ.totient : ℝ)⁻¹ * (Q ^ 2 * (k : ℝ) ^ 2 * r₀) * D) *
            (V ^ (3 * ε - 1) * min (V / M) 1)) := by ring
    _ ≤ ((Nat.clog 2 B₀ + 1 : ℕ) : ℝ) * (Cn₀ * Z * Bw * T * P * S) *
          ((K₁ * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * (Q ^ 2 * k * D₀ / g)) *
            (((2 : ℝ) ^ j) ^ (3 * ε) * (16 / N))) := by
        rw [hcore]
        have hW0 : 0 ≤ Cn₀ * Z * Bw * T * P * S :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCn₀ hZ0) hBw) hT0.le) hP0) hS0
        have hX0 : 0 ≤ ((ℓ : ℝ) / ℓ.totient) * (Q ^ 2 * k * D₀ / g) :=
          mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hD₀) (by positivity))
        have hY0 : 0 ≤ V ^ (3 * ε - 1) * min (V / M) 1 :=
          mul_nonneg (by positivity) (le_min (by positivity) zero_le_one)
        have hK0 : 0 ≤ K₁ * (((g * k * B₀ : ℕ) : ℝ)) ^ ε * (Q ^ 2 * k * D₀ / g) :=
          mul_nonneg (by positivity) (div_nonneg (mul_nonneg (by positivity) hD₀) (by positivity))
        refine mul_le_mul (mul_le_mul_of_nonneg_right hclog hW0)
          (mul_le_mul hcore' (hmin.trans (mul_le_mul_of_nonneg_right hVj (by positivity))) hY0 hK0)
          (mul_nonneg hX0 hY0) (mul_nonneg (by positivity) hW0)
    _ = Enear * S := by
        rw [hEnear]; ring
