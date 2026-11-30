-- Prove2me | solution 1 for FranklKupavskii2022.EMC.lp_finite_s_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:04:18.107147+00:00
-- url     : https://prove2.me/submissions/b7b1d086-ec11-4451-8ba3-06cbe57353db

import Mathlib
import Definitions.hex_0c.hex_5d.Def_FranklKupavskii2022_EMC_layerLP

open FranklKupavskii2022.EMC

theorem FS_dF_ge (n2 n : ℕ) (a : ℝ) (ha : 0 ≤ a) : ∀ r : ℕ,
    (∀ j < r, a * ((n - j : ℕ) : ℝ) ≤ ((n2 - j : ℕ) : ℝ)) →
    a ^ r * (n.descFactorial r : ℝ) ≤ (n2.descFactorial r : ℝ)
  | 0, _ => by simp
  | r + 1, h => by
    have ih := FS_dF_ge n2 n a ha r (fun j hj => h j (by omega))
    have hr := h r (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast
    have h0 : (0 : ℝ) ≤ a ^ r * (n.descFactorial r : ℝ) := by positivity
    have h1 : (0 : ℝ) ≤ ((n - r : ℕ) : ℝ) := by positivity
    calc a ^ (r + 1) * (((n - r : ℕ) : ℝ) * (n.descFactorial r : ℝ))
        = (a * ((n - r : ℕ) : ℝ)) * (a ^ r * (n.descFactorial r : ℝ)) := by ring
      _ ≤ ((n2 - r : ℕ) : ℝ) * (n2.descFactorial r : ℝ) :=
          mul_le_mul hr ih h0 (by positivity)

theorem FS_dF_le (n2 n : ℕ) (a : ℝ) (ha : 0 ≤ a) : ∀ r : ℕ,
    (∀ j < r, ((n2 - j : ℕ) : ℝ) ≤ a * ((n - j : ℕ) : ℝ)) →
    (n2.descFactorial r : ℝ) ≤ a ^ r * (n.descFactorial r : ℝ)
  | 0, _ => by simp
  | r + 1, h => by
    have ih := FS_dF_le n2 n a ha r (fun j hj => h j (by omega))
    have hr := h r (by omega)
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast
    calc ((n2 - r : ℕ) : ℝ) * (n2.descFactorial r : ℝ)
        ≤ (a * ((n - r : ℕ) : ℝ)) * (a ^ r * (n.descFactorial r : ℝ)) :=
          mul_le_mul hr ih (by positivity) (by positivity)
      _ = a ^ (r + 1) * (((n - r : ℕ) : ℝ) * (n.descFactorial r : ℝ)) := by ring

/-- part (A): the λ-term. -/
theorem FS_lambda (s K m : ℕ) (hs : 3000 ≤ s) (hK : 2 ≤ K)
    (hlo : (1666 / 1000 : ℝ) * s * K - 1 ≤ m) :
    (m.choose K : ℝ) * (1 - 1 / (4997 / 3000 * (K : ℝ))) ^ K ≤ ((m - s).choose K : ℝ) := by
  have hsr : (3000 : ℝ) ≤ s := by exact_mod_cast hs
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  set a : ℝ := 1 - 1 / (4997 / 3000 * (K : ℝ)) with ha_def
  have hcK : (0 : ℝ) < 4997 / 3000 * K := by positivity
  have ha0 : 0 ≤ a := by
    rw [ha_def, sub_nonneg, div_le_one hcK]; nlinarith
  -- key: m - K + 1 ≥ c₁ s K, and m ≥ s + K
  have hbig : (4997 / 3000 : ℝ) * s * K + K ≤ m + 1 := by nlinarith
  have hstep : ∀ j < K, a * ((m - j : ℕ) : ℝ) ≤ (((m - s) - j : ℕ) : ℝ) := by
    intro j hj
    have hjr : (j : ℝ) + 1 ≤ K := by exact_mod_cast hj
    have hmj : j ≤ m := by
      have : (j : ℝ) ≤ m := by nlinarith
      exact_mod_cast this
    have hmsj : s + j ≤ m := by
      have : (s : ℝ) + j ≤ m := by nlinarith
      exact_mod_cast this
    rw [Nat.cast_sub hmj, show m - s - j = m - (s + j) by omega, Nat.cast_sub hmsj]
    push_cast
    rw [ha_def]
    have hmK : (4997 / 3000 : ℝ) * s * K ≤ (m : ℝ) - j := by linarith
    rw [sub_mul, one_mul, div_mul_eq_mul_div, one_mul]
    have : (s : ℝ) ≤ ((m : ℝ) - j) / (4997 / 3000 * K) := by
      rw [le_div_iff₀ hcK]; linarith
    linarith
  have h := FS_dF_ge (m - s) m a ha0 K hstep
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at h
  push_cast at h
  have hf : (0 : ℝ) < (K.factorial : ℝ) := by exact_mod_cast K.factorial_pos
  nlinarith

/-- part (B): one layer term. -/
theorem FS_layer (s K m i : ℕ) (hs : 3000 ≤ s) (hK : 2 ≤ K) (hi4 : 4 ≤ i) (hiK : i ≤ K)
    (hlo : (1666 / 1000 : ℝ) * s * K - 1 ≤ m) (hhi : (m : ℝ) ≤ 5 / 3 * s * K) :
    ((i : ℝ) - 3) / (4 * i) * (layerBound m s (K + 1) i : ℝ) ≤ s * (m.choose K : ℝ) * lpTerm K i := by
  have hsr : (3000 : ℝ) ≤ s := by exact_mod_cast hs
  have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
  have hir : (4 : ℝ) ≤ i := by exact_mod_cast hi4
  have hiKr : (i : ℝ) ≤ K := by exact_mod_cast hiK
  have hbig : (4997 / 3000 : ℝ) * s * K + K ≤ m + 1 := by nlinarith
  have hKm : K ≤ m := by
    have : (K : ℝ) ≤ m := by nlinarith
    exact_mod_cast this
  set m' := m + 1 - (i + 1) * (s + 1) with hm'
  set b : ℝ := 1 - ((i : ℝ) + 1) / (5 / 3 * (K : ℝ)) with hb
  have hc2 : (0 : ℝ) < 5 / 3 * K := by positivity
  have hb0 : 0 ≤ b := by
    rw [hb, sub_nonneg, div_le_one hc2]; nlinarith
  have hb1 : b ≤ 1 := by
    rw [hb]; have : 0 ≤ ((i : ℝ) + 1) / (5 / 3 * (K : ℝ)) := by positivity
    linarith
  have hm0 : (0 : ℝ) < m := by nlinarith
  -- m' ≤ b m
  have hm'b : (m' : ℝ) ≤ b * m := by
    have hbm : b * m = m - ((i : ℝ) + 1) * (m / (5 / 3 * K)) := by rw [hb]; ring
    have hq : (m : ℝ) / (5 / 3 * K) ≤ s := by rw [div_le_iff₀ hc2]; linarith
    by_cases h : (i + 1) * (s + 1) ≤ m + 1
    · rw [hm', Nat.cast_sub h]; push_cast
      rw [hbm]
      have : ((i : ℝ) + 1) * (m / (5 / 3 * K)) ≤ ((i : ℝ) + 1) * s :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      nlinarith
    · rw [hm', Nat.sub_eq_zero_of_le (by omega)]; push_cast; positivity
  -- Bc bound: Bc * Q ≤ b^(K-i) * C * D
  set Bc := m'.choose (K - i) with hBc
  set C := m.choose K with hC
  set D := K.descFactorial i with hD
  have hstep : ∀ j < K - i, ((m' - j : ℕ) : ℝ) ≤ b * ((m - j : ℕ) : ℝ) := by
    intro j hj
    have hjm : j ≤ m := by omega
    rw [Nat.cast_sub hjm]
    by_cases hj' : j ≤ m'
    · rw [Nat.cast_sub hj']
      have : (j : ℝ) * b ≤ j := by nlinarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]
      nlinarith
    · rw [Nat.sub_eq_zero_of_le (by omega)]; push_cast
      have : (j : ℝ) ≤ m := by exact_mod_cast hjm
      exact mul_nonneg hb0 (by linarith)
  have h1 := FS_dF_le m' m b hb0 (K - i) hstep
  have hsplit := Nat.descFactorial_mul_descFactorial (n := m) (show K - i ≤ K by omega)
  rw [show K - (K - i) = i by omega] at hsplit
  have hpow := Nat.pow_sub_le_descFactorial (m - (K - i)) i
  rw [show m - (K - i) + 1 - i = m - K + 1 by omega] at hpow
  have hfac := Nat.factorial_mul_descFactorial hiK
  have eB : (m'.descFactorial (K - i) : ℝ) = ((K - i).factorial : ℝ) * Bc := by
    rw [hBc]; exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose _ _
  have eC : (m.descFactorial K : ℝ) = ((K - i).factorial : ℝ) * D * C := by
    rw [hC, hD]
    have := Nat.descFactorial_eq_factorial_mul_choose m K
    rw [← hfac] at this
    have h' : m.descFactorial K = (K - i).factorial * K.descFactorial i * m.choose K := by
      rw [this]
    exact_mod_cast h'
  set Q : ℝ := ((m - K + 1 : ℕ) : ℝ) ^ i with hQ
  have hQle : Q ≤ ((m - (K - i)).descFactorial i : ℝ) := by rw [hQ]; exact_mod_cast hpow
  have hmK1 : ((m - K + 1 : ℕ) : ℝ) = (m : ℝ) - K + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hKm]; push_cast; ring
  have hQpos : 0 < Q := by
    rw [hQ, hmK1]; apply pow_pos; have : (K : ℝ) ≤ m := by exact_mod_cast hKm
    linarith
  have hBQ : (Bc : ℝ) * Q ≤ b ^ (K - i) * C * D := by
    have hfp : (0 : ℝ) < ((K - i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hmdf : (m.descFactorial K : ℝ) =
        ((m - (K - i)).descFactorial i : ℝ) * (m.descFactorial (K - i) : ℝ) := by
      exact_mod_cast hsplit.symm
    have hd0 : (0 : ℝ) ≤ (m.descFactorial (K - i) : ℝ) := by positivity
    have : ((K - i).factorial : ℝ) * ((Bc : ℝ) * Q) ≤ ((K - i).factorial : ℝ) * (b ^ (K - i) * C * D) := by
      calc ((K - i).factorial : ℝ) * ((Bc : ℝ) * Q) = (m'.descFactorial (K - i) : ℝ) * Q := by
            rw [eB]; ring
        _ ≤ (b ^ (K - i) * (m.descFactorial (K - i) : ℝ)) * Q :=
            mul_le_mul_of_nonneg_right h1 hQpos.le
        _ ≤ (b ^ (K - i) * (m.descFactorial (K - i) : ℝ)) * ((m - (K - i)).descFactorial i : ℝ) :=
            mul_le_mul_of_nonneg_left hQle (by positivity)
        _ = b ^ (K - i) * (m.descFactorial K : ℝ) := by rw [hmdf]; ring
        _ = ((K - i).factorial : ℝ) * (b ^ (K - i) * C * D) := by rw [eC]; ring
    exact le_of_mul_le_mul_left this hfp
  -- A bound
  have hA : (((i * (s + 1) - 1).choose (i + 1) : ℕ) : ℝ) * ((i + 1).factorial : ℝ) ≤
      ((i : ℝ) * (s + 1)) ^ (i + 1) := by
    have h := Nat.choose_le_pow_div (α := ℝ) (i + 1) (i * (s + 1) - 1)
    have hfp : (0 : ℝ) < ((i + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [le_div_iff₀ hfp] at h
    refine le_trans h ?_
    have : ((i * (s + 1) - 1 : ℕ) : ℝ) ≤ (i : ℝ) * (s + 1) := by
      have : ((i * (s + 1) - 1 : ℕ) : ℝ) ≤ ((i * (s + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      push_cast at this; exact this
    exact pow_le_pow_left₀ (by positivity) this _
  -- scaling inequality: (s+1)^(i+1) * (c₁K)^i ≤ s ρ^(i+1) Q
  have hscale : ((s : ℝ) + 1) ^ (i + 1) * ((4997 / 3000 : ℝ) ^ i * (K : ℝ) ^ i) ≤
      s * (2001 / 2000 : ℝ) ^ (i + 1) * Q := by
    have e1 : (s : ℝ) + 1 ≤ s * (2001 / 2000) := by linarith
    have e2 : ((s : ℝ) + 1) * (4997 / 3000 * K) ≤ (2001 / 2000) * ((m : ℝ) - K + 1) := by
      nlinarith
    rw [hQ, hmK1]
    calc ((s : ℝ) + 1) ^ (i + 1) * ((4997 / 3000 : ℝ) ^ i * (K : ℝ) ^ i)
        = ((s : ℝ) + 1) * (((s : ℝ) + 1) * (4997 / 3000 * K)) ^ i := by
          rw [mul_pow, mul_pow, pow_succ]; ring
      _ ≤ (s * (2001 / 2000)) * ((2001 / 2000) * ((m : ℝ) - K + 1)) ^ i :=
          mul_le_mul e1 (pow_le_pow_left₀ (by positivity) e2 _) (by positivity) (by positivity)
      _ = s * (2001 / 2000 : ℝ) ^ (i + 1) * ((m : ℝ) - K + 1) ^ i := by
          rw [mul_pow, pow_succ]; ring
  -- assemble
  have hw : (0 : ℝ) ≤ ((i : ℝ) - 3) / (4 * i) := div_nonneg (by linarith) (by positivity)
  have hlb : layerBound m s (K + 1) i = (i * (s + 1) - 1).choose (i + 1) * Bc := by
    rw [layerBound, hBc, hm']; congr 2; omega
  unfold lpTerm
  rw [hlb]; push_cast
  set A := (((i * (s + 1) - 1).choose (i + 1) : ℕ) : ℝ) with hAdef
  set P : ℝ := ((i + 1).factorial : ℝ) with hP
  set R : ℝ := (4997 / 3000 : ℝ) ^ i * (K : ℝ) ^ i with hR
  have hPpos : 0 < P := by rw [hP]; exact_mod_cast Nat.factorial_pos _
  have hRpos : 0 < R := by rw [hR]; positivity
  have hA0 : 0 ≤ A := by positivity
  have hB0 : (0 : ℝ) ≤ Bc := by positivity
  -- goal: w * (A * Bc) ≤ s * C * (w * ρ^(i+1) * (D * i^(i+1) / (P * R)) * b^(K-i))
  have key : A * Bc * (P * R) ≤ s * (2001 / 2000 : ℝ) ^ (i + 1) * (i : ℝ) ^ (i + 1) * D * C * b ^ (K - i) := by
    have k1 : A * P * (Bc * Q) * R ≤ ((i : ℝ) * (s + 1)) ^ (i + 1) * (b ^ (K - i) * C * D) * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul hA hBQ (by positivity) (by positivity)) hRpos.le
    have k2 : ((i : ℝ) * (s + 1)) ^ (i + 1) * (b ^ (K - i) * C * D) * R ≤
        (i : ℝ) ^ (i + 1) * (b ^ (K - i) * C * D) * (s * (2001 / 2000 : ℝ) ^ (i + 1) * Q) := by
      have := mul_le_mul_of_nonneg_left hscale
        (show (0 : ℝ) ≤ (i : ℝ) ^ (i + 1) * (b ^ (K - i) * C * D) by positivity)
      calc ((i : ℝ) * (s + 1)) ^ (i + 1) * (b ^ (K - i) * C * D) * R
          = (i : ℝ) ^ (i + 1) * (b ^ (K - i) * C * D) * (((s : ℝ) + 1) ^ (i + 1) * R) := by
            rw [mul_pow]; ring
        _ ≤ _ := this
    have : A * Bc * (P * R) * Q ≤
        (s * (2001 / 2000 : ℝ) ^ (i + 1) * (i : ℝ) ^ (i + 1) * D * C * b ^ (K - i)) * Q := by
      calc A * Bc * (P * R) * Q = A * P * (Bc * Q) * R := by ring
        _ ≤ _ := k1
        _ ≤ _ := k2
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hQpos
  have hgoal : A * Bc ≤ s * C * ((2001 / 2000 : ℝ) ^ (i + 1) * (D * (i : ℝ) ^ (i + 1) / (P * R)) * b ^ (K - i)) := by
    rw [show s * C * ((2001 / 2000 : ℝ) ^ (i + 1) * (D * (i : ℝ) ^ (i + 1) / (P * R)) * b ^ (K - i)) =
      (s * (2001 / 2000 : ℝ) ^ (i + 1) * (i : ℝ) ^ (i + 1) * D * C * b ^ (K - i)) / (P * R) by
        field_simp]
    rw [le_div_iff₀ (by positivity)]; exact key
  calc ((i : ℝ) - 3) / (4 * i) * (A * Bc)
      ≤ ((i : ℝ) - 3) / (4 * i) * (s * C * ((2001 / 2000 : ℝ) ^ (i + 1) * (D * (i : ℝ) ^ (i + 1) / (P * R)) * b ^ (K - i))) :=
        mul_le_mul_of_nonneg_left hgoal hw
    _ = _ := by rw [hP, hR, hb]; ring

theorem solution :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ K : ℕ, 2 ≤ K → ∀ m : ℕ,
      (1666 / 1000 : ℝ) * s * K - 1 ≤ m → (m : ℝ) ≤ 5 / 3 * s * K →
      3 / 4 * s * ((m.choose K : ℝ) - ((m - s).choose K : ℝ)) +
          ∑ i ∈ Finset.Icc 4 K, ((i : ℝ) - 3) / (4 * i) * (layerBound m s (K + 1) i : ℝ) ≤
        s * (m.choose K : ℝ) * lpBound K := by
  refine ⟨3000, fun s hs K hK m hlo hhi => ?_⟩
  have hA := FS_lambda s K m hs hK hlo
  have hB : ∑ i ∈ Finset.Icc 4 K, ((i : ℝ) - 3) / (4 * i) * (layerBound m s (K + 1) i : ℝ) ≤
      ∑ i ∈ Finset.Icc 4 K, s * (m.choose K : ℝ) * lpTerm K i :=
    Finset.sum_le_sum (fun i hi => by
      simp only [Finset.mem_Icc] at hi
      exact FS_layer s K m i hs hK hi.1 hi.2 hlo hhi)
  rw [← Finset.mul_sum] at hB
  unfold lpBound
  have hs0 : (0 : ℝ) ≤ s := by positivity
  nlinarith
