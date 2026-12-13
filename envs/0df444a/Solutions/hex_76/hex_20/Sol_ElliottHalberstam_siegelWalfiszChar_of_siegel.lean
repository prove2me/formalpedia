-- Prove2me | solution 1 for ElliottHalberstam.siegelWalfiszChar_of_siegel
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:31:26.814285+00:00
-- url     : https://prove2.me/submissions/8c5e3b77-52ff-4508-817d-a57a1f44651f

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Theorems.hex_f5.hex_d0.Thm_ElliottHalberstam_absorb
import Theorems.hex_2b.hex_0e.Thm_ElliottHalberstam_exists_norm_sum_vmLog_le
import Theorems.hex_4e.hex_d1.Thm_ElliottHalberstam_norm_sum_mul_le_abel_aux

section
open Finset ArithmeticFunction

namespace ElliottHalberstam

/-- `ψ(V) ≤ V log V`. -/
theorem sum_vonMangoldt_le (V : ℕ) : ∑ e ∈ Ioc 0 V, Λ e ≤ V * Real.log V := by
  calc ∑ e ∈ Ioc 0 V, Λ e ≤ ∑ _e ∈ Ioc 0 V, Real.log V := by
        refine sum_le_sum fun e he ↦ vonMangoldt_le_log.trans ?_
        have he' := mem_Ioc.1 he
        exact Real.log_le_log (by exact_mod_cast he'.1) (by exact_mod_cast he'.2)
    _ = V * Real.log V := by rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]

end ElliottHalberstam
end

section
open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The trivial bound `|∑_{n ≤ N} Λ(n) χ(n)| ≤ N log N`. -/
theorem norm_sum_vonMangoldt_char_le {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤ N * Real.log N := by
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum fun n _ ↦ ?_) (sum_vonMangoldt_le N))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)

end ElliottHalberstam
end

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ElliottHalberstam
set_option maxHeartbeats 1000000 in
theorem solution (hS : SiegelStatement) : SiegelWalfiszCharStatement := by
  intro A hA
  set k : ℕ := ⌈16 * A⌉₊ + 15 with hk
  have hkA : 16 * A + 15 ≤ k := by
    rw [hk]; push_cast; linarith [Nat.le_ceil (16 * A)]
  obtain ⟨C₂, hC₂, y₁, hT⟩ := exists_norm_sum_vmLog_le hS k (A := A + 1) (by linarith)
  obtain ⟨Ca, hCa, hab⟩ := absorb 1 (β := 1 / 2) (A := A) (by norm_num) hA
  set Y : ℝ := max y₁ 1 with hY
  have hY1 : 1 ≤ Y := le_max_right _ _
  set L₁ : ℝ := max 6 (max (3 * 3 ^ A) (3 * Real.log Y)) with hL₁
  have hL₁6 : 6 ≤ L₁ := le_max_left _ _
  refine ⟨L₁ ^ (A + 1) + Ca + 2 * 3 ^ k * C₂, by positivity, fun x hx q hq1 hq χ hχ ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hx0 : 0 < x := by linarith
  set L : ℝ := Real.log x with hL
  have hL0 : 0 < L := Real.log_pos (by linarith)
  have hLA0 : 0 < L ^ A := Real.rpow_pos_of_pos hL0 A
  set N : ℕ := ⌊x⌋₊ with hN
  have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN1 : 1 ≤ N := Nat.floor_pos.2 (by linarith)
  have hlogN : Real.log N ≤ L := Real.log_le_log (by exact_mod_cast hN1) hNx
  have hXA0 : 0 ≤ x / L ^ A := by positivity
  by_cases hLL : L < L₁
  · -- small `x`: the trivial bound
    have htriv : ‖psiChar x χ‖ ≤ x * L := by
      refine (norm_sum_vonMangoldt_char_le χ N).trans ?_
      exact mul_le_mul hNx hlogN (Real.log_nonneg (by exact_mod_cast hN1)) hx0.le
    have h1 : L ^ (A + 1) ≤ L₁ ^ (A + 1) := Real.rpow_le_rpow hL0.le hLL.le (by linarith)
    have h2 : x * L = L ^ (A + 1) * (x / L ^ A) := by
      rw [Real.rpow_add_one hL0.ne']; field_simp
    rw [mul_div_assoc]
    calc ‖psiChar x χ‖ ≤ L ^ (A + 1) * (x / L ^ A) := by rw [← h2]; exact htriv
      _ ≤ L₁ ^ (A + 1) * (x / L ^ A) := mul_le_mul_of_nonneg_right h1 hXA0
      _ ≤ (L₁ ^ (A + 1) + Ca + 2 * 3 ^ k * C₂) * (x / L ^ A) := by
          refine mul_le_mul_of_nonneg_right ?_ hXA0
          have : 0 ≤ 2 * 3 ^ k * C₂ := by positivity
          linarith
  · rw [not_lt] at hLL
    have hL6 : 6 ≤ L := hL₁6.trans hLL
    have hL3A : 3 * 3 ^ A ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLL
    have hL3Y : 3 * Real.log Y ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hLL
    have hL1 : 1 ≤ L := by linarith
    -- `√x ≥ 2`
    have hx7 : 7 ≤ x := by
      have h1 : Real.exp 6 ≤ x := by
        rw [← Real.exp_log hx0]; exact Real.exp_le_exp.2 hL6
      have := Real.add_one_le_exp (6 : ℝ); linarith
    have hsq2 : 2 ≤ √x := Real.le_sqrt_of_sq_le (by linarith)
    have hsqx : √x ≤ x := by
      have h1 : √x * √x = x := Real.mul_self_sqrt hx0.le
      nlinarith
    set N₀ : ℕ := ⌊√x⌋₊ with hN₀
    have hN₀le : (N₀ : ℝ) ≤ √x := Nat.floor_le (by linarith)
    have hN₀lt : √x < N₀ + 1 := Nat.lt_floor_add_one _
    have hN₀half : √x / 2 ≤ N₀ := by linarith
    have hN₀1 : (1 : ℝ) ≤ N₀ := by linarith
    have hN₀N : N₀ ≤ N := Nat.floor_le_floor hsqx
    have hlogN₀ : L / 3 ≤ Real.log N₀ := by
      have h1 : Real.log (√x / 2) ≤ Real.log N₀ := Real.log_le_log (by linarith) hN₀half
      rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt hx0.le] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
      rw [← hL] at h1
      linarith
    set Θ : ℝ := (L ^ (15 / 16 : ℝ)) ^ (k + 1) with hΘ
    have hΘ0 : 0 < Θ := by rw [hΘ]; positivity
    -- the bound for the weighted sums at integers in `[N₀, N]`
    have hTm : ∀ m : ℕ, N₀ ≤ m → m ≤ N → ‖∑ n ∈ Ioc 0 m, vmLog k χ n‖ ≤ C₂ * x * Θ := by
      intro m hm1 hm2
      have hm1' : (N₀ : ℝ) ≤ m := Nat.cast_le.2 hm1
      have hmx : (m : ℝ) ≤ x := (Nat.cast_le.2 hm2).trans hNx
      have hm0 : (0 : ℝ) < m := by linarith
      have hlogm : L / 3 ≤ Real.log m := hlogN₀.trans (Real.log_le_log (by linarith) hm1')
      have hlogmL : Real.log m ≤ L := Real.log_le_log hm0 hmx
      have hlogm0 : 0 < Real.log m := by linarith
      have hy₁ : y₁ ≤ m := by
        have h1 : Real.log Y ≤ Real.log m := by linarith
        have h2 : Y ≤ m := (Real.log_le_log_iff (by linarith) hm0).1 h1
        exact (le_max_left _ _).trans h2
      have hqm : (q : ℝ) ≤ Real.log m ^ (A + 1) := by
        have h3 : (3 : ℝ) ^ A ≤ Real.log m := by linarith
        calc (q : ℝ) ≤ L ^ A := hq
          _ ≤ (3 * Real.log m) ^ A := Real.rpow_le_rpow hL0.le (by linarith) hA.le
          _ = 3 ^ A * Real.log m ^ A := Real.mul_rpow (by norm_num) hlogm0.le
          _ ≤ Real.log m * Real.log m ^ A :=
              mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hlogm0.le _)
          _ = Real.log m ^ (A + 1) := by rw [Real.rpow_add_one hlogm0.ne']; ring
      have h := hT m hy₁ q χ hχ hqm
      rw [Nat.floor_natCast] at h
      refine h.trans ?_
      have hpow : (Real.log m ^ (15 / 16 : ℝ)) ^ (k + 1) ≤ Θ :=
        pow_le_pow_left₀ (Real.rpow_nonneg hlogm0.le _)
          (Real.rpow_le_rpow hlogm0.le hlogmL (by norm_num)) _
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmx hC₂.le) hpow
        (pow_nonneg (Real.rpow_nonneg hlogm0.le _) _) (by positivity)
    -- split the sum at `N₀`
    have hsplit : psiChar x χ = ∑ n ∈ Ioc 0 N₀, (Λ n : ℂ) * χ (n : ZMod q)
        + ∑ n ∈ Ioc N₀ N, (Λ n : ℂ) * χ (n : ZMod q) := by
      rw [psiChar, ← hN, sum_Ioc_consecutive _ (Nat.zero_le _) hN₀N]
    -- the initial segment
    have hfirst : ‖∑ n ∈ Ioc 0 N₀, (Λ n : ℂ) * χ (n : ZMod q)‖ ≤ Ca * (x / L ^ A) := by
      refine (norm_sum_vonMangoldt_char_le χ N₀).trans ?_
      have h1 : Real.log N₀ ≤ L := (Real.log_le_log (by linarith) hN₀le).trans
        (Real.log_le_log (by linarith) hsqx)
      have h2 := hab x hx
      rw [pow_one, ← Real.sqrt_eq_rpow] at h2
      refine le_trans ?_ h2
      rw [mul_comm]
      exact mul_le_mul h1 hN₀le (by linarith) hL0.le
    -- the main range, by partial summation
    set G : ℕ → ℝ := fun n ↦ (Real.log n ^ k)⁻¹ with hG
    have hGanti : ∀ n : ℕ, N₀ + 1 ≤ n → G (n + 1) ≤ G n := by
      intro n hn
      have hn2 : (2 : ℝ) ≤ n := by
        have : ((N₀ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn
        push_cast at this; linarith
      have hlogpos : 0 < Real.log n := Real.log_pos (by linarith)
      have hlogle : Real.log n ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by linarith) (by push_cast; linarith)
      rw [hG]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hlogpos.le hlogle k)
    have hterm : ∀ n ∈ Ico (N₀ + 1) (N + 1),
        (Λ n : ℂ) * χ (n : ZMod q) = vmLog k χ n * (G n : ℂ) := by
      intro n hn
      have hn' := mem_Ico.1 hn
      have hn2 : (2 : ℝ) ≤ n := by
        have : ((N₀ + 1 : ℕ) : ℝ) ≤ n := Nat.cast_le.2 hn'.1
        push_cast at this; linarith
      have hlogne : ((Real.log n : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.log_pos (by linarith)).ne'
      rw [vmLog, hG]
      simp only [Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp
    have hB : ∀ m, N₀ + 1 ≤ m → m ≤ N + 1 →
        ‖∑ n ∈ Ico (N₀ + 1) m, vmLog k χ n‖ ≤ 2 * (C₂ * x * Θ) := by
      intro m hm1 hm2
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hm' : N₀ ≤ m' := by omega
      have e : ∑ n ∈ Ico (N₀ + 1) (m' + 1), vmLog k χ n
          = ∑ n ∈ Ioc 0 m', vmLog k χ n - ∑ n ∈ Ioc 0 N₀, vmLog k χ n := by
        rw [← sum_Ioc_consecutive _ (Nat.zero_le _) hm', add_sub_cancel_left]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext n; simp only [mem_Ico, mem_Ioc]; omega
      rw [e]
      have a1 := hTm m' hm' (by omega)
      have a2 := hTm N₀ le_rfl hN₀N
      refine (norm_sub_le _ _).trans ?_
      linarith
    have hIco : Ioc N₀ N = Ico (N₀ + 1) (N + 1) := by
      ext n; simp only [mem_Ico, mem_Ioc]; omega
    have habel := norm_sum_mul_le_abel_aux (vmLog k χ) (fun n ↦ (G n : ℂ)) (2 * (C₂ * x * Θ))
      (N₀ + 1) (N + 1) (by omega) hB
    have hGN0 : 0 ≤ G (N + 1) := by rw [hG]; positivity
    have htel : ‖((G (N + 1) : ℝ) : ℂ)‖
        + ∑ n ∈ Ico (N₀ + 1) (N + 1), ‖((G (n + 1) : ℝ) : ℂ) - (G n : ℂ)‖ = G (N₀ + 1) := by
      have h1 : ∀ n ∈ Ico (N₀ + 1) (N + 1),
          ‖((G (n + 1) : ℝ) : ℂ) - (G n : ℂ)‖ = -(G (n + 1) - G n) := by
        intro n hn
        have := hGanti n (mem_Ico.1 hn).1
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      rw [sum_congr rfl h1, sum_neg_distrib, sum_Ico_sub G (by omega : N₀ + 1 ≤ N + 1),
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hGN0]
      ring
    rw [htel] at habel
    have hGle : G (N₀ + 1) ≤ 3 ^ k / L ^ k := by
      have h1 : L / 3 ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) :=
        hlogN₀.trans (Real.log_le_log (by linarith) (by push_cast; linarith))
      have h2 : (L / 3) ^ k ≤ Real.log ((N₀ + 1 : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity) h1 k
      rw [hG]
      calc (Real.log ((N₀ + 1 : ℕ) : ℝ) ^ k)⁻¹ ≤ ((L / 3) ^ k)⁻¹ := inv_anti₀ (by positivity) h2
        _ = 3 ^ k / L ^ k := by rw [div_pow, inv_div]
    have hΘL : Θ / L ^ k ≤ 1 / L ^ A := by
      rw [div_le_div_iff₀ (by positivity) hLA0, one_mul]
      have e1 : Θ = L ^ ((15 / 16 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
        rw [hΘ, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      have e2 : L ^ k = L ^ ((k : ℕ) : ℝ) := (Real.rpow_natCast L k).symm
      rw [e1, e2, ← Real.rpow_add hL0]
      refine Real.rpow_le_rpow_of_exponent_le hL1 ?_
      push_cast; linarith
    have hsecond : ‖∑ n ∈ Ioc N₀ N, (Λ n : ℂ) * χ (n : ZMod q)‖
        ≤ 2 * 3 ^ k * C₂ * (x / L ^ A) := by
      rw [hIco, sum_congr rfl hterm]
      refine habel.trans ?_
      calc 2 * (C₂ * x * Θ) * G (N₀ + 1) ≤ 2 * (C₂ * x * Θ) * (3 ^ k / L ^ k) :=
            mul_le_mul_of_nonneg_left hGle (by positivity)
        _ = 2 * 3 ^ k * C₂ * x * (Θ / L ^ k) := by ring
        _ ≤ 2 * 3 ^ k * C₂ * x * (1 / L ^ A) :=
            mul_le_mul_of_nonneg_left hΘL (by positivity)
        _ = 2 * 3 ^ k * C₂ * (x / L ^ A) := by ring
    rw [hsplit, mul_div_assoc]
    refine (norm_add_le _ _).trans ?_
    have hpos : 0 ≤ L₁ ^ (A + 1) * (x / L ^ A) := by positivity
    calc _ ≤ Ca * (x / L ^ A) + 2 * 3 ^ k * C₂ * (x / L ^ A) := add_le_add hfirst hsecond
      _ ≤ (L₁ ^ (A + 1) + Ca + 2 * 3 ^ k * C₂) * (x / L ^ A) := by linarith
