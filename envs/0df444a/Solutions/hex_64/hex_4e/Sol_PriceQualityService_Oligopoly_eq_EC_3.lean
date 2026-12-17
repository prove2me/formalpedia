-- Prove2me | solution 1 for PriceQualityService.Oligopoly.eq_EC_3
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T09:54:08.996839+00:00
-- url     : https://prove2.me/submissions/0d2a3a3f-886f-4b07-825b-505c9fadff58

import Mathlib
import Definitions.hex_c6.hex_f9.Def_PriceQualityService_Oligopoly_Model

namespace EqEC3Aux

/-- Own-firm profit as a function of the markup `m` and the "net utility" `z`, the other firms
summarized by `B`. -/
noncomputable def G (B m z : ℝ) : ℝ := m * Real.exp (z - m) / (B + Real.exp (z - m))

theorem G_pos (B z : ℝ) (hB : 0 < B) : 0 < G B 1 z := by
  unfold G
  have := Real.exp_pos (z - 1)
  positivity

theorem G_nonpos (B m z : ℝ) (hB : 0 < B) (hm : m ≤ 0) : G B m z ≤ 0 := by
  unfold G
  have := Real.exp_pos (z - m)
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  exact mul_nonpos_of_nonpos_of_nonneg hm this.le

theorem G_lt (B m z z' : ℝ) (hB : 0 < B) (hm : 0 < m) (hz : z < z') : G B m z < G B m z' := by
  unfold G
  have he := Real.exp_pos (z - m)
  have he' := Real.exp_pos (z' - m)
  have hlt : Real.exp (z - m) < Real.exp (z' - m) := Real.exp_lt_exp.mpr (by linarith)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have : m * Real.exp (z - m) * B < m * Real.exp (z' - m) * B := by
    apply mul_lt_mul_of_pos_right _ hB
    exact mul_lt_mul_of_pos_left hlt hm
  nlinarith

end EqEC3Aux

open EqEC3Aux PriceQualityService.Oligopoly in
theorem solution {N : ℕ} (α a b c s : Fin N → ℝ) (hc : ∀ i, 0 < c i) (ts tl : ℝ)
    (x : Fin N → ℝ × ℝ × ℝ) (hx : IsOligopolyEquilibrium α a b c s ts tl x) (i : Fin N) :
    qualities x i = (α i + durations x i * b i) / (2 * c i) ∧
      ∀ τ ∈ Set.Icc ts tl, durationIndex α a b c s i τ ≤ durationIndex α a b c s i (durations x i) := by
  obtain ⟨hfeas, hnash⟩ := hx
  -- attraction of firm j at strategy y
  set att : Fin N → ℝ × ℝ × ℝ → ℝ :=
    fun j y => Real.exp (α j * y.2.1 - y.1 + y.2.2 * s j) with hatt
  set mk : ℝ × ℝ × ℝ → ℝ := fun y => y.1 - c i * y.2.1 ^ 2 - y.2.2 * (a i - b i * y.2.1) with hmk
  set Z : ℝ → ℝ → ℝ := fun q t => α i * q + t * s i - c i * q ^ 2 - t * (a i - b i * q) with hZ
  set B : ℝ := 1 + ∑ j ∈ Finset.univ.erase i, att j (x j) with hB
  have hB0 : 0 < B := by
    have : 0 ≤ ∑ j ∈ Finset.univ.erase i, att j (x j) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    linarith
  have hprof : ∀ y : ℝ × ℝ × ℝ,
      firmProfit α a b c s (prices (Function.update x i y)) (qualities (Function.update x i y))
        (durations (Function.update x i y)) i = G B (mk y) (Z y.2.1 y.2.2) := by
    intro y
    have hsum : ∑ j, PriceQualityService.Joint.attraction α s (prices (Function.update x i y))
        (qualities (Function.update x i y)) (durations (Function.update x i y)) j =
        att i y + ∑ j ∈ Finset.univ.erase i, att j (x j) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · simp [PriceQualityService.Joint.attraction, prices, qualities, durations, hatt]
      · apply Finset.sum_congr rfl
        intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [PriceQualityService.Joint.attraction, prices, qualities, durations, hatt,
          Function.update_of_ne hji]
    simp only [firmProfit, PriceQualityService.Joint.choiceProb, hsum]
    have hai : PriceQualityService.Joint.attraction α s (prices (Function.update x i y))
        (qualities (Function.update x i y)) (durations (Function.update x i y)) i =
        Real.exp (Z y.2.1 y.2.2 - mk y) := by
      simp only [PriceQualityService.Joint.attraction, prices, qualities, durations,
        Function.update_self, hZ, hmk]
      congr 1; ring
    have hmi : PriceQualityService.Joint.markup a b c (prices (Function.update x i y))
        (qualities (Function.update x i y)) (durations (Function.update x i y)) i = mk y := by
      simp only [PriceQualityService.Joint.markup, prices, qualities, durations,
        Function.update_self, hmk]
    have hatti : att i y = Real.exp (Z y.2.1 y.2.2 - mk y) := by
      simp only [hatt, hZ, hmk]; congr 1; ring
    rw [hai, hmi, hatti, G, hB]
    ring
  set m0 := mk (x i) with hm0
  set q0 := (x i).2.1
  set t0 := (x i).2.2
  set z0 := Z q0 t0 with hz0
  have hx0 : firmProfit α a b c s (prices x) (qualities x) (durations x) i = G B m0 z0 := by
    have := hprof (x i)
    rw [Function.update_eq_self] at this
    exact this
  have hdev : ∀ m q t, t ∈ Set.Icc ts tl → G B m (Z q t) ≤ G B m0 z0 := by
    intro m q t ht
    set y : ℝ × ℝ × ℝ := (m + c i * q ^ 2 + t * (a i - b i * q), q, t)
    have h := hnash i y ht
    simp only at h
    rw [hprof y, hx0] at h
    have hmy : mk y = m := by simp only [hmk, y]; ring
    rw [hmy] at h
    exact h
  have ht0 : t0 ∈ Set.Icc ts tl := hfeas i
  have hm0pos : 0 < m0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hdev 1 q0 t0 ht0
    have h2 := G_pos B z0 hB0
    have h3 := G_nonpos B m0 z0 hB0 hcon
    linarith
  have hzmax : ∀ q t, t ∈ Set.Icc ts tl → Z q t ≤ z0 := by
    intro q t ht
    by_contra hcon
    push Not at hcon
    have := G_lt B m0 z0 (Z q t) hB0 hm0pos hcon
    have := hdev m0 q t ht
    linarith
  have hci := hc i
  -- completing the square
  have hsq : ∀ q t, Z ((α i + t * b i) / (2 * c i)) t - Z q t =
      c i * (q - (α i + t * b i) / (2 * c i)) ^ 2 := by
    intro q t
    simp only [hZ]
    field_simp
    ring
  have hq : q0 = (α i + t0 * b i) / (2 * c i) := by
    have h1 := hzmax ((α i + t0 * b i) / (2 * c i)) t0 ht0
    have h2 := hsq q0 t0
    have h3 : c i * (q0 - (α i + t0 * b i) / (2 * c i)) ^ 2 ≤ 0 := by
      rw [← h2]; simp only [hz0] at h1; linarith
    have h4 : (q0 - (α i + t0 * b i) / (2 * c i)) ^ 2 = 0 := by
      have := sq_nonneg (q0 - (α i + t0 * b i) / (2 * c i))
      have h5 : c i * (q0 - (α i + t0 * b i) / (2 * c i)) ^ 2 = 0 :=
        le_antisymm h3 (mul_nonneg hci.le this)
      rcases mul_eq_zero.mp h5 with h | h
      · linarith
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4
    linarith
  have hDI : ∀ t, Z ((α i + t * b i) / (2 * c i)) t =
      durationIndex α a b c s i t + α i ^ 2 / (4 * c i) := by
    intro t
    simp only [hZ, durationIndex]
    field_simp
    ring
  refine ⟨hq, ?_⟩
  intro τ hτ
  have h1 := hzmax ((α i + τ * b i) / (2 * c i)) τ hτ
  rw [hDI, hz0, hq, hDI] at h1
  show durationIndex α a b c s i τ ≤ durationIndex α a b c s i t0
  linarith
