-- Prove2me | solution 1 for MultiunitProphetEVT.regret_constant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:50:50.362723+00:00
-- url     : https://prove2.me/submissions/859bd1e9-1a1b-4c40-8103-74118d5969d9

import Mathlib
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq
import Definitions.hex_ad.hex_20.Def_MultiunitProphetEVT_WSeq

open MultiunitProphetEVT Filter Set

section
variable {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {v : ℕ → ℝ} (hv : IsVSeq γ v)
include hγ0 hγ1 hv

/-- `v k ≥ 1` and `v` is nondecreasing from `k = 1` on. -/
private lemma v_ge_one : ∀ k : ℕ, 1 ≤ k → 1 ≤ v k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [hv.1]
  | succ k hk ih =>
    have := (hv.2 (k + 1) (by omega)).1
    simp only [Nat.add_sub_cancel] at this
    linarith

/-- The increment identity `Δ_k^{1/γ - 1} v_k = 1`, i.e. `Δ_k = v_k^{-γ/(1-γ)}`. -/
private lemma incr_eq : ∀ k : ℕ, 2 ≤ k → v k - v (k - 1) = v k ^ (-γ / (1 - γ)) := by
  intro k hk
  obtain ⟨hpos, hroot⟩ := hv.2 k hk
  set Δ := v k - v (k - 1) with hΔ
  have hroot' := (hroot Δ hpos).mpr rfl
  have hvk : 1 ≤ v k := v_ge_one hγ0 hγ1 hv k (by omega)
  set β := 1 / γ - 1 with hβ
  have hβpos : 0 < β := by rw [hβ, sub_pos, lt_div_iff₀ hγ0]; linarith
  have h1 : Δ ^ (1 / γ) = Δ * Δ ^ β := by
    rw [← Real.rpow_one_add' hpos.le (by positivity)]; congr 1; rw [hβ]; ring
  have h2 : Δ ^ β * v k = 1 := by
    have : v k = Δ + v (k - 1) := by rw [hΔ]; ring
    rw [this]; rw [h1] at hroot'; linarith
  -- Δ = (Δ^β)^(1/β) = (1/v)^(1/β)
  have h3 : Δ ^ β = (v k)⁻¹ := by
    field_simp; linarith
  have h4 : Δ = (Δ ^ β) ^ (1 / β) := by
    rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hβpos.ne', Real.rpow_one]
  rw [h4, h3, Real.inv_rpow (by linarith), ← Real.rpow_neg (by linarith)]
  congr 1
  rw [hβ]; field_simp

/-- Linear lower bound: `v_k^{γ/(1-γ)} (v_k - 1) ≥ k - 1`. -/
private lemma lin_lower : ∀ k : ℕ, 1 ≤ k → (k : ℝ) - 1 ≤ v k ^ (γ / (1 - γ)) * (v k - 1) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [hv.1]; simp
  | succ k hk ih =>
    have hΔ := incr_eq hγ0 hγ1 hv (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hΔ
    have hvk := v_ge_one hγ0 hγ1 hv k hk
    have hvk1 := v_ge_one hγ0 hγ1 hv (k + 1) (by omega)
    have hmono : v k ≤ v (k + 1) := by
      have := (hv.2 (k + 1) (by omega)).1; simp only [Nat.add_sub_cancel] at this; linarith
    have hone : v (k + 1) ^ (γ / (1 - γ)) * (v (k + 1) - v k) = 1 := by
      rw [hΔ, ← Real.rpow_add (by linarith)]
      have : γ / (1 - γ) + -γ / (1 - γ) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hpow : v k ^ (γ / (1 - γ)) ≤ v (k + 1) ^ (γ / (1 - γ)) :=
      Real.rpow_le_rpow (by linarith) hmono (div_nonneg hγ0.le (by linarith))
    have hnn : 0 ≤ v k - 1 := by linarith
    calc ((k + 1 : ℕ) : ℝ) - 1 = 1 + ((k : ℝ) - 1) := by push_cast; ring
      _ ≤ 1 + v k ^ (γ / (1 - γ)) * (v k - 1) := by linarith
      _ ≤ 1 + v (k + 1) ^ (γ / (1 - γ)) * (v k - 1) := by gcongr
      _ = v (k + 1) ^ (γ / (1 - γ)) * (v (k + 1) - 1) := by linear_combination (-1 : ℝ) * hone

/-- `s_k ≥ (1-γ)(k-1)`. -/
private lemma s_lower : ∀ k : ℕ, 1 ≤ k → (1 - γ) * ((k : ℝ) - 1) ≤ (1 - γ) * v k ^ (1 / (1 - γ)) := by
  intro k hk
  have hvk := v_ge_one hγ0 hγ1 hv k hk
  have h1γne : (1 : ℝ) - γ ≠ 0 := by linarith
  have h1 : v k ^ (1 / (1 - γ)) = v k ^ (γ / (1 - γ)) * v k := by
    rw [← Real.rpow_add_one (by linarith)]; congr 1; field_simp; ring
  have h2 := lin_lower hγ0 hγ1 hv k hk
  have h3 : 0 ≤ v k ^ (γ / (1 - γ)) := Real.rpow_nonneg (by linarith) _
  have : v k ^ (γ / (1 - γ)) * (v k - 1) ≤ v k ^ (1 / (1 - γ)) := by
    rw [h1]; nlinarith
  have h1γ : 0 < 1 - γ := by linarith
  nlinarith

/-- The exact step of `s`: `s_{k-1} = s_k (1 - (1-γ)/s_k)^{1/(1-γ)}`, with `0 < 1 - (1-γ)/s_k ≤ 1`. -/
private lemma s_step : ∀ k : ℕ, 2 ≤ k →
    let sk := (1 - γ) * v k ^ (1 / (1 - γ))
    let u := (1 - γ) / sk
    0 < 1 - u ∧ u ≤ 1 ∧ 0 < u ∧
      (1 - γ) * v (k - 1) ^ (1 / (1 - γ)) = sk * (1 - u) ^ (1 / (1 - γ)) := by
  intro k hk sk u
  have h1γ : 0 < 1 - γ := by linarith
  have hvk := v_ge_one hγ0 hγ1 hv k (by omega)
  have hvk1 := v_ge_one hγ0 hγ1 hv (k - 1) (by omega)
  have hvpos : 0 < v k := by linarith
  have hu : u = v k ^ (-(1 / (1 - γ))) := by
    simp only [u, sk]
    rw [Real.rpow_neg hvpos.le]
    field_simp
  have hΔ := incr_eq hγ0 hγ1 hv k hk
  have hsplit : v k ^ (-γ / (1 - γ)) = v k * v k ^ (-(1 / (1 - γ))) := by
    rw [← Real.rpow_one_add' hvpos.le]
    · congr 1; field_simp; ring
    · intro h
      have h' : -γ / (1 - γ) = 0 := by rw [← h]; field_simp; ring
      rw [div_eq_zero_iff] at h'
      rcases h' with h' | h' <;> linarith
  have hvprev : v (k - 1) = v k * (1 - u) := by
    rw [hu, mul_sub, mul_one, ← hsplit]; linarith
  have hupos : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos hvpos _
  have h1u : 0 < 1 - u := by
    have : 0 < v k * (1 - u) := by rw [← hvprev]; linarith
    exact (pos_iff_pos_of_mul_pos this).mp hvpos
  refine ⟨h1u, by linarith, hupos, ?_⟩
  rw [hvprev, Real.mul_rpow hvpos.le h1u.le]
  simp only [sk]; ring

/-- `s_k - 1 ≤ s_{k-1}`. -/
private lemma s_step_lower : ∀ k : ℕ, 2 ≤ k →
    (1 - γ) * v k ^ (1 / (1 - γ)) - 1 ≤ (1 - γ) * v (k - 1) ^ (1 / (1 - γ)) := by
  intro k hk
  obtain ⟨h1u, hu1, hupos, heq⟩ := s_step hγ0 hγ1 hv k hk
  set sk := (1 - γ) * v k ^ (1 / (1 - γ)) with hsk
  set u := (1 - γ) / sk with hu
  have h1γ : 0 < 1 - γ := by linarith
  have hskpos : 0 < sk := by
    have := v_ge_one hγ0 hγ1 hv k (by omega)
    positivity
  rw [heq]
  have hq : 1 ≤ 1 / (1 - γ) := by rw [le_div_iff₀ h1γ]; linarith
  have hb := one_add_mul_self_le_rpow_one_add (show (-1 : ℝ) ≤ -u by linarith) hq
  have : 1 + 1 / (1 - γ) * -u = 1 - 1 / sk := by
    rw [hu]; field_simp; ring
  rw [this, show 1 + -u = 1 - u by ring] at hb
  have : sk * (1 - 1 / sk) = sk - 1 := by field_simp
  nlinarith

/-- If `s_k ≥ 1` then `s_{k-1} ≤ s_k - 1 + 1/s_k`. -/
private lemma s_step_upper : ∀ k : ℕ, 2 ≤ k → 1 ≤ (1 - γ) * v k ^ (1 / (1 - γ)) →
    (1 - γ) * v (k - 1) ^ (1 / (1 - γ)) ≤
      (1 - γ) * v k ^ (1 / (1 - γ)) - 1 + 1 / ((1 - γ) * v k ^ (1 / (1 - γ))) := by
  intro k hk hs1
  obtain ⟨h1u, hu1, hupos, heq⟩ := s_step hγ0 hγ1 hv k hk
  set sk := (1 - γ) * v k ^ (1 / (1 - γ)) with hsk
  set u := (1 - γ) / sk with hu
  have h1γ : 0 < 1 - γ := by linarith
  have hskpos : 0 < sk := by linarith
  rw [heq]
  set q := 1 / (1 - γ) with hq
  have hqu : q * u = 1 / sk := by rw [hq, hu]; field_simp
  -- (1-u)^q ≤ exp(-u)^q = exp(-qu)
  have h1 : (1 - u) ^ q ≤ Real.exp (-(q * u)) := by
    have hle : 1 - u ≤ Real.exp (-u) := by
      have := Real.add_one_le_exp (-u); linarith
    calc (1 - u) ^ q ≤ (Real.exp (-u)) ^ q :=
          Real.rpow_le_rpow h1u.le hle (by rw [hq]; positivity)
      _ = Real.exp (-(q * u)) := by
          rw [← Real.exp_mul]; congr 1; ring
  have hx : |-(q * u)| ≤ 1 := by
    rw [abs_neg, hqu, abs_of_pos (by positivity)]
    rw [div_le_one hskpos]; exact hs1
  have h2 := Real.abs_exp_sub_one_sub_id_le hx
  have h3 : Real.exp (-(q * u)) ≤ 1 - q * u + (q * u) ^ 2 := by
    have := (abs_le.mp h2).2; nlinarith
  rw [hqu] at h3 h1
  have h4 : (1 - u) ^ q ≤ 1 - 1 / sk + (1 / sk) ^ 2 := h1.trans h3
  have h5 : sk * (1 - 1 / sk + (1 / sk) ^ 2) = sk - 1 + 1 / sk := by
    field_simp
  calc sk * (1 - u) ^ q ≤ sk * (1 - 1 / sk + (1 / sk) ^ 2) := by gcongr
    _ = sk - 1 + 1 / sk := h5

/-- `s_k ≤ k`. -/
private lemma s_le : ∀ k : ℕ, 1 ≤ k → (1 - γ) * v k ^ (1 / (1 - γ)) ≤ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => rw [hv.1]; simp; linarith
  | succ k hk ih =>
    have := s_step_lower hγ0 hγ1 hv (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    push_cast; linarith

private lemma s_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ (1 - γ) * v k ^ (1 / (1 - γ)) := by
  have := v_ge_one hγ0 hγ1 hv k hk
  have h1γ : 0 < 1 - γ := by linarith
  positivity

/-- The deficit `k - s_k` grows at most like `k^{1/4}`. -/
private lemma deficit_le : ∃ A B : ℝ, ∀ k : ℕ, 1 ≤ k →
    (k : ℝ) - (1 - γ) * v k ^ (1 / (1 - γ)) ≤ A + B * (k : ℝ) ^ ((1 : ℝ) / 4) := by
  have h1γ : 0 < 1 - γ := by linarith
  obtain ⟨K0, hK0⟩ := exists_nat_ge (2 + 1 / (1 - γ))
  have hK0' : (2 : ℝ) + 1 / (1 - γ) ≤ K0 := hK0
  have hK02 : 2 ≤ K0 := by
    have h0 : 0 < 1 / (1 - γ) := by positivity
    have : (2 : ℝ) ≤ K0 := by linarith
    exact_mod_cast this
  set B : ℝ := 8 / (1 - γ) with hB
  have hBpos : 0 < B := by positivity
  refine ⟨K0, B, fun k hk => ?_⟩
  have hkpow : 0 ≤ B * (k : ℝ) ^ ((1 : ℝ) / 4) := by positivity
  rcases le_or_gt k K0 with hkK | hkK
  · have := s_nonneg hγ0 hγ1 hv k hk
    have : (k : ℝ) ≤ K0 := by exact_mod_cast hkK
    linarith
  · -- induction from K0
    have key : ∀ m : ℕ, K0 ≤ m →
        (m : ℝ) - (1 - γ) * v m ^ (1 / (1 - γ)) ≤ K0 + B * (m : ℝ) ^ ((1 : ℝ) / 4) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        have := s_nonneg hγ0 hγ1 hv K0 (by omega)
        have : 0 ≤ B * (K0 : ℝ) ^ ((1 : ℝ) / 4) := by positivity
        linarith
      | succ m hm ih =>
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        have hmK : (K0 : ℝ) ≤ m := by exact_mod_cast hm
        have hslow := s_lower hγ0 hγ1 hv (m + 1) (by omega)
        push_cast at hslow
        have hs1 : 1 ≤ (1 - γ) * v (m + 1) ^ (1 / (1 - γ)) := by
          have : 1 ≤ (1 - γ) * ((m : ℝ) + 1 - 1) := by
            rw [show (m : ℝ) + 1 - 1 = m by ring]
            have : 1 / (1 - γ) ≤ m := by linarith
            rw [div_le_iff₀ h1γ] at this; linarith
          linarith
        have hup := s_step_upper hγ0 hγ1 hv (m + 1) (by omega) hs1
        simp only [Nat.add_sub_cancel] at hup
        set sm1 := (1 - γ) * v (m + 1) ^ (1 / (1 - γ)) with hsm1
        set sm := (1 - γ) * v m ^ (1 / (1 - γ)) with hsm
        -- 1/s_{m+1} ≤ 1/((1-γ) m)
        have hinv : 1 / sm1 ≤ 1 / ((1 - γ) * m) := by
          apply one_div_le_one_div_of_le (by positivity)
          have : (1 - γ) * ((m : ℝ) + 1 - 1) = (1 - γ) * m := by ring
          linarith
        -- (m+1)^{1/4} - m^{1/4} ≥ 1/(4 (m+1))
        have hroot : (m : ℝ) ^ ((1 : ℝ) / 4) + 1 / (4 * ((m : ℝ) + 1)) ≤
            ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) := by
          have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hb := rpow_one_add_le_one_add_mul_self
            (show (-1 : ℝ) ≤ -(1 / ((m : ℝ) + 1)) by
              rw [neg_le_neg_iff, div_le_one hpos]; linarith)
            (show (0 : ℝ) ≤ 1 / 4 by norm_num) (show (1 : ℝ) / 4 ≤ 1 by norm_num)
          have hnn : 0 ≤ 1 + -(1 / ((m : ℝ) + 1)) := by
            have : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
            linarith
          have hmpow : (m : ℝ) ^ ((1 : ℝ) / 4) =
              ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 + -(1 / ((m : ℝ) + 1))) ^ ((1 : ℝ) / 4) := by
            rw [← Real.mul_rpow hpos.le hnn]; congr 1; field_simp; ring
          have hr1 : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) :=
            Real.one_le_rpow (by linarith) (by norm_num)
          rw [hmpow]
          have : ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 + -(1 / ((m : ℝ) + 1))) ^ ((1 : ℝ) / 4) ≤
              ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 + 1 / 4 * -(1 / ((m : ℝ) + 1))) := by
            gcongr
          have h2 : ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 + 1 / 4 * -(1 / ((m : ℝ) + 1))) =
              ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) -
                ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 / (4 * ((m : ℝ) + 1))) := by
            field_simp; ring
          have h3 : 1 / (4 * ((m : ℝ) + 1)) ≤
              ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) * (1 / (4 * ((m : ℝ) + 1))) := by
            have : 0 ≤ 1 / (4 * ((m : ℝ) + 1)) := by positivity
            nlinarith
          linarith
        have hBm : 1 / ((1 - γ) * m) ≤ B * (1 / (4 * ((m : ℝ) + 1))) := by
          rw [hB]
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        push_cast
        have : (m : ℝ) + 1 - sm1 ≤ (m : ℝ) - sm + 1 / sm1 := by linarith
        calc (m : ℝ) + 1 - sm1 ≤ (m : ℝ) - sm + 1 / sm1 := this
          _ ≤ K0 + B * (m : ℝ) ^ ((1 : ℝ) / 4) + B * (1 / (4 * ((m : ℝ) + 1))) := by linarith
          _ ≤ K0 + B * ((m : ℝ) + 1) ^ ((1 : ℝ) / 4) := by nlinarith
    exact key k hkK.le

end

/-- The loss function `D(s,k) = γ s^{1-γ}/(1-γ) + k s^{-γ} - k^{1-γ}/(1-γ)`: two-sided bounds. -/
private lemma D_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {s k : ℝ} (hs : 0 < s) (hk : 0 < k) :
    0 ≤ γ * s ^ (1 - γ) / (1 - γ) + k * s ^ (-γ) - k ^ (1 - γ) / (1 - γ) ∧
    (s ≠ k → 0 < γ * s ^ (1 - γ) / (1 - γ) + k * s ^ (-γ) - k ^ (1 - γ) / (1 - γ)) ∧
    γ * s ^ (1 - γ) / (1 - γ) + k * s ^ (-γ) - k ^ (1 - γ) / (1 - γ) ≤
      γ * (s - k) ^ 2 / ((1 - γ) * s ^ (1 + γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hsγ : 0 < s ^ γ := Real.rpow_pos_of_pos hs γ
  set E := γ * s + (1 - γ) * k - k * (s / k) ^ γ with hE
  have hkey : γ * s ^ (1 - γ) / (1 - γ) + k * s ^ (-γ) - k ^ (1 - γ) / (1 - γ) =
      E / ((1 - γ) * s ^ γ) := by
    rw [hE, Real.div_rpow hs.le hk.le, Real.rpow_sub hs, Real.rpow_one, Real.rpow_neg hs.le,
      Real.rpow_sub hk, Real.rpow_one]
    field_simp
  have hden : 0 < (1 - γ) * s ^ γ := by positivity
  rw [hkey]
  have hr : -1 ≤ s / k - 1 := by
    have : 0 < s / k := by positivity
    linarith
  have hlin : k * (1 + γ * (s / k - 1)) = (1 - γ) * k + γ * s := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · apply div_nonneg _ hden.le
    have hb := rpow_one_add_le_one_add_mul_self hr hγ0.le hγ1.le
    rw [show 1 + (s / k - 1) = s / k by ring] at hb
    have : k * (s / k) ^ γ ≤ k * (1 + γ * (s / k - 1)) := by gcongr
    rw [hE]; linarith
  · intro hsk
    apply div_pos _ hden
    have hne : s / k - 1 ≠ 0 := by
      intro h
      have : s / k = 1 := by linarith
      rw [div_eq_one_iff_eq hk.ne'] at this
      exact hsk this
    have hb := rpow_one_add_lt_one_add_mul_self hr hne hγ0 hγ1
    rw [show 1 + (s / k - 1) = s / k by ring] at hb
    have : k * (s / k) ^ γ < k * (1 + γ * (s / k - 1)) := by gcongr
    rw [hE]; linarith
  · -- (s/k)^γ ≥ 1 + γ log(s/k) ≥ 1 + γ (1 - k/s)
    have hsk : 0 < s / k := by positivity
    have h1 : 1 + γ * Real.log (s / k) ≤ (s / k) ^ γ := by
      rw [Real.rpow_def_of_pos hsk]
      have := Real.add_one_le_exp (Real.log (s / k) * γ)
      linarith [mul_comm γ (Real.log (s / k))]
    have h2 : 1 - k / s ≤ Real.log (s / k) := by
      have := Real.one_sub_inv_le_log_of_pos hsk
      rwa [inv_div] at this
    have h3 : k * (1 + γ * (1 - k / s)) ≤ k * (s / k) ^ γ := by
      have : 1 + γ * (1 - k / s) ≤ 1 + γ * Real.log (s / k) := by gcongr
      gcongr; linarith
    have hEle : E ≤ γ * (s - k) ^ 2 / s := by
      have : γ * (s - k) ^ 2 / s = γ * s + (1 - γ) * k - k * (1 + γ * (1 - k / s)) := by
        field_simp; ring
      rw [this, hE]; linarith
    calc E / ((1 - γ) * s ^ γ) ≤ γ * (s - k) ^ 2 / s / ((1 - γ) * s ^ γ) := by gcongr
      _ = γ * (s - k) ^ 2 / ((1 - γ) * s ^ (1 + γ)) := by
          rw [Real.rpow_add hs, Real.rpow_one]; field_simp

/-- Log-convexity bounds for Gamma ratios. -/
private lemma gamma_ratio_le {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℝ} (hx : 0 < x) :
    Real.Gamma (x + γ) ≤ Real.Gamma (x + 1) * x ^ (γ - 1) := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x) (t := x + 1)
    (a := 1 - γ) (b := γ) hx (by linarith) (by linarith) hγ0 (by ring)
  rw [show (1 - γ) * x + γ * (x + 1) = x + γ by ring] at h
  have hG : Real.Gamma x = Real.Gamma (x + 1) / x := by
    rw [Real.Gamma_add_one hx.ne']; field_simp
  have hGp : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [hG, Real.div_rpow hGp.le hx.le, div_mul_eq_mul_div, ← Real.rpow_add hGp,
    show 1 - γ + γ = 1 by ring, Real.rpow_one] at h
  calc Real.Gamma (x + γ) ≤ Real.Gamma (x + 1) / x ^ (1 - γ) := h
    _ = Real.Gamma (x + 1) * x ^ (γ - 1) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, neg_sub]

private lemma gamma_shift_bounds {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {x : ℝ} (hx : 0 < x) :
    (x / (x + 1)) ^ γ ≤ x ^ γ * Real.Gamma (x + 1) / Real.Gamma (x + 1 + γ) ∧
    x ^ γ * Real.Gamma (x + 1) / Real.Gamma (x + 1 + γ) ≤ 1 := by
  have hG1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (x + 1 + γ) := Real.Gamma_pos_of_pos (by linarith)
  have hG3 : 0 < Real.Gamma (x + γ) := Real.Gamma_pos_of_pos (by linarith)
  constructor
  · -- Γ(x+1+γ) ≤ Γ(x+1) (x+1)^γ
    have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x + 1) (t := x + 2)
      (a := 1 - γ) (b := γ) (by linarith) (by linarith) (by linarith) hγ0 (by ring)
    rw [show (1 - γ) * (x + 1) + γ * (x + 2) = x + 1 + γ by ring,
      show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one (show x + 1 ≠ 0 by linarith),
      Real.mul_rpow (by linarith) hG1.le, ← mul_assoc, mul_comm (Real.Gamma (x + 1) ^ (1 - γ)),
      mul_assoc, ← Real.rpow_add hG1, show 1 - γ + γ = 1 by ring, Real.rpow_one] at h
    rw [Real.div_rpow hx.le (by linarith), le_div_iff₀ hG2]
    calc x ^ γ / (x + 1) ^ γ * Real.Gamma (x + 1 + γ)
        ≤ x ^ γ / (x + 1) ^ γ * ((x + 1) ^ γ * Real.Gamma (x + 1)) := by gcongr
      _ = x ^ γ * Real.Gamma (x + 1) := by
          have : 0 < (x + 1) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
          field_simp
  · -- Γ(x+1) ≤ Γ(x+γ)^γ Γ(x+1+γ)^(1-γ) = Γ(x+1+γ) (x+γ)^(-γ)
    have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := x + γ) (t := x + 1 + γ)
      (a := γ) (b := 1 - γ) (by linarith) (by linarith) hγ0 (by linarith) (by ring)
    rw [show γ * (x + γ) + (1 - γ) * (x + 1 + γ) = x + 1 by ring] at h
    have hGs : Real.Gamma (x + γ) = Real.Gamma (x + 1 + γ) / (x + γ) := by
      rw [show x + 1 + γ = (x + γ) + 1 by ring, Real.Gamma_add_one (by linarith)]
      field_simp
    rw [hGs, Real.div_rpow hG2.le (by linarith), div_mul_eq_mul_div, ← Real.rpow_add hG2,
      show γ + (1 - γ) = 1 by ring, Real.rpow_one] at h
    rw [div_le_one hG2]
    have hxγ : 0 < (x + γ) ^ γ := Real.rpow_pos_of_pos (by linarith) γ
    have hxle : x ^ γ ≤ (x + γ) ^ γ := Real.rpow_le_rpow hx.le (by linarith) hγ0.le
    calc x ^ γ * Real.Gamma (x + 1) ≤ (x + γ) ^ γ * (Real.Gamma (x + 1 + γ) / (x + γ) ^ γ) := by
          gcongr
      _ = Real.Gamma (x + 1 + γ) := by field_simp

section
variable {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {v : ℕ → ℝ} (hv : IsVSeq γ v)
include hγ0 hγ1 hv

/-- `v_k/(1-γ)^γ = s_k^{1-γ}/(1-γ)`. -/
private lemma g_eq (k : ℕ) (hk : 1 ≤ k) :
    v k / (1 - γ) ^ γ = ((1 - γ) * v k ^ (1 / (1 - γ))) ^ (1 - γ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hvk := v_ge_one hγ0 hγ1 hv k hk
  rw [Real.mul_rpow h1γ.le (by positivity), ← Real.rpow_mul (by linarith),
    one_div_mul_cancel h1γ.ne', Real.rpow_one, Real.rpow_sub h1γ, Real.rpow_one]
  have : 0 < (1 - γ) ^ γ := by positivity
  field_simp

/-- `g_k - g_{k-1} = s_k^{-γ}` for `k ≥ 2`. -/
private lemma g_diff (k : ℕ) (hk : 2 ≤ k) :
    v k / (1 - γ) ^ γ - v (k - 1) / (1 - γ) ^ γ = ((1 - γ) * v k ^ (1 / (1 - γ))) ^ (-γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hvk := v_ge_one hγ0 hγ1 hv k (by omega)
  rw [← sub_div, incr_eq hγ0 hγ1 hv k hk, Real.mul_rpow h1γ.le (by positivity),
    ← Real.rpow_mul (by linarith), Real.rpow_neg h1γ.le]
  rw [show 1 / (1 - γ) * -γ = -γ / (1 - γ) by ring]
  field_simp

end

/-- The recursion of `w`: `(k+γ) w_k - k w_{k-1} = k^{1-γ}/(1-γ)` for `k ≥ 2`. -/
private lemma w_rec {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) (hk : 2 ≤ k) :
    ((k : ℝ) + γ) * wSeq γ k - k * wSeq γ (k - 1) = (k : ℝ) ^ (1 - γ) / (1 - γ) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm : m ≠ 0 := by omega
  simp only [wSeq, if_neg hm, Nat.add_sub_cancel]
  push_cast
  have : (0 : ℝ) < (m : ℝ) + 1 + γ := by positivity
  field_simp
  ring

private lemma w_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) : wSeq γ 1 = (1 - γ ^ 2)⁻¹ := by
  simp [wSeq]

section
variable {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {v : ℕ → ℝ} (hv : IsVSeq γ v)
include hγ0 hγ1 hv

/-- the error `e_k = g_k - w_k` (with `e_0 = 0`). -/
private noncomputable def eS (γ : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else v k / (1 - γ) ^ γ - wSeq γ k

/-- `D_k`. -/
private noncomputable def DS (γ : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  γ * ((1 - γ) * v k ^ (1 / (1 - γ))) ^ (1 - γ) / (1 - γ) +
    k * ((1 - γ) * v k ^ (1 / (1 - γ))) ^ (-γ) - (k : ℝ) ^ (1 - γ) / (1 - γ)

private lemma e_rec (k : ℕ) (hk : 1 ≤ k) :
    ((k : ℝ) + γ) * eS γ v k - k * eS γ v (k - 1) = DS γ v k := by
  have h1γ : 0 < 1 - γ := by linarith
  rcases Nat.lt_or_ge k 2 with hk2 | hk2
  · obtain rfl : k = 1 := by omega
    simp only [eS, DS, one_ne_zero, if_false, Nat.sub_self, if_true, Nat.cast_one, hv.1,
      Real.one_rpow, mul_one, w_one hγ0 hγ1, Real.one_rpow]
    rw [Real.rpow_sub h1γ, Real.rpow_one, Real.rpow_neg h1γ.le]
    have : 0 < (1 - γ) ^ γ := by positivity
    have : (1 - γ ^ 2) = (1 - γ) * (1 + γ) := by ring
    rw [this]
    field_simp
    ring
  · have hk0 : k ≠ 0 := by omega
    have hk1 : k - 1 ≠ 0 := by omega
    simp only [eS, DS, if_neg hk0, if_neg hk1]
    have hw := w_rec hγ0 hγ1 k hk2
    have hg := g_diff hγ0 hγ1 hv k hk2
    have hge := g_eq hγ0 hγ1 hv k (by omega)
    have hge' : γ * ((1 - γ) * v k ^ (1 / (1 - γ))) ^ (1 - γ) / (1 - γ) =
        γ * (v k / (1 - γ) ^ γ) := by rw [hge]; ring
    rw [← hg, hge']
    linear_combination (-1 : ℝ) * hw

/-- `Γ(k+1+γ)/Γ(k+1) · e_k = Σ_{i<k} Γ(i+1+γ)/Γ(i+2) D_{i+1}`. -/
private lemma e_sum (k : ℕ) :
    Real.Gamma ((k : ℝ) + 1 + γ) / Real.Gamma ((k : ℝ) + 1) * eS γ v k =
      ∑ i ∈ Finset.range k,
        Real.Gamma ((i : ℝ) + 1 + γ) / Real.Gamma ((i : ℝ) + 2) * DS γ v (i + 1) := by
  induction k with
  | zero => simp [eS]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hrec := e_rec hγ0 hγ1 hv (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    rw [← hrec]
    push_cast
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hG1 : Real.Gamma ((k : ℝ) + 1 + 1) = ((k : ℝ) + 1) * Real.Gamma ((k : ℝ) + 1) :=
      Real.Gamma_add_one hk1.ne'
    have hG2 : Real.Gamma ((k : ℝ) + 1 + 1 + γ) =
        ((k : ℝ) + 1 + γ) * Real.Gamma ((k : ℝ) + 1 + γ) := by
      rw [show (k : ℝ) + 1 + 1 + γ = ((k : ℝ) + 1 + γ) + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    have hGp : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos hk1
    rw [hG1, hG2, show (k : ℝ) + 2 = (k : ℝ) + 1 + 1 by ring, hG1]
    field_simp
    ring

end

section
variable {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {v : ℕ → ℝ} (hv : IsVSeq γ v)
include hγ0 hγ1 hv

private lemma s_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (1 - γ) * v k ^ (1 / (1 - γ)) := by
  have := v_ge_one hγ0 hγ1 hv k hk
  have h1γ : 0 < 1 - γ := by linarith
  positivity

private lemma t_nonneg (i : ℕ) :
    0 ≤ Real.Gamma ((i : ℝ) + 1 + γ) / Real.Gamma ((i : ℝ) + 2) * DS γ v (i + 1) := by
  have hG1 : 0 < Real.Gamma ((i : ℝ) + 1 + γ) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((i : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
  apply mul_nonneg (by positivity)
  exact (D_bounds hγ0 hγ1 (s_pos hγ0 hγ1 hv (i + 1) (by omega))
    (show (0 : ℝ) < ((i + 1 : ℕ) : ℝ) by positivity)).1

private lemma t_zero_pos :
    0 < Real.Gamma (((0 : ℕ) : ℝ) + 1 + γ) / Real.Gamma (((0 : ℕ) : ℝ) + 2) * DS γ v (0 + 1) := by
  have hG1 : 0 < Real.Gamma (((0 : ℕ) : ℝ) + 1 + γ) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma (((0 : ℕ) : ℝ) + 2) := Real.Gamma_pos_of_pos (by positivity)
  apply mul_pos (by positivity)
  apply (D_bounds hγ0 hγ1 (s_pos hγ0 hγ1 hv (0 + 1) (by omega))
    (show (0 : ℝ) < ((0 + 1 : ℕ) : ℝ) by positivity)).2.1
  simp only [zero_add, hv.1, Real.one_rpow, mul_one, Nat.cast_one]
  linarith

private lemma t_bound : ∃ K : ℝ, ∀ i : ℕ,
    Real.Gamma ((i : ℝ) + 1 + γ) / Real.Gamma ((i : ℝ) + 2) * DS γ v (i + 1) ≤
      K * (((i + 1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
  obtain ⟨A, B, hAB⟩ := deficit_le hγ0 hγ1 hv
  have h1γ : 0 < 1 - γ := by linarith
  set A' := |A| + |B| with hA'
  set c := (1 - γ) / 2 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨γ * A' ^ 2 / ((1 - γ) * c ^ (1 + γ)), fun i => ?_⟩
  set x : ℝ := ((i + 1 : ℕ) : ℝ) with hx
  have hx1 : 1 ≤ x := by rw [hx]; exact_mod_cast (show 1 ≤ i + 1 by omega)
  have hxpos : 0 < x := by linarith
  set s := (1 - γ) * v (i + 1) ^ (1 / (1 - γ)) with hs
  have hspos : 0 < s := s_pos hγ0 hγ1 hv (i + 1) (by omega)
  -- Gamma ratio
  have hGr : Real.Gamma ((i : ℝ) + 1 + γ) / Real.Gamma ((i : ℝ) + 2) ≤ x ^ (γ - 1) := by
    have h := gamma_ratio_le hγ0 hγ1 hxpos
    have hG2 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
    have e1 : (i : ℝ) + 1 + γ = x + γ := by rw [hx]; push_cast; ring
    have e2 : (i : ℝ) + 2 = x + 1 := by rw [hx]; push_cast; ring
    rw [e1, e2, div_le_iff₀ hG2]; linarith
  -- deficit
  have hq1 : 1 ≤ x ^ ((1 : ℝ) / 4) := Real.one_le_rpow hx1 (by norm_num)
  have hdef : x - s ≤ A' * x ^ ((1 : ℝ) / 4) := by
    have h := hAB (i + 1) (by omega)
    have : A ≤ |A| * x ^ ((1 : ℝ) / 4) := by
      calc A ≤ |A| := le_abs_self A
        _ ≤ |A| * x ^ ((1 : ℝ) / 4) := le_mul_of_one_le_right (abs_nonneg _) hq1
    have : B * x ^ ((1 : ℝ) / 4) ≤ |B| * x ^ ((1 : ℝ) / 4) := by
      gcongr; exact le_abs_self B
    rw [hA']; linarith
  have hdef0 : 0 ≤ x - s := by
    have := s_le hγ0 hγ1 hv (i + 1) (by omega); rw [hx]; linarith
  have hsq : (s - x) ^ 2 ≤ A' ^ 2 * x ^ ((1 : ℝ) / 2) := by
    have h2 : (x ^ ((1 : ℝ) / 4)) ^ 2 = x ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]; norm_num
    rw [← h2, ← mul_pow, show (s - x) ^ 2 = (x - s) ^ 2 by ring]
    exact pow_le_pow_left₀ hdef0 hdef 2
  -- lower bound on s
  have hslow : c * x ≤ s := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      rw [hs, hx]; simp only [zero_add, hv.1, Real.one_rpow, mul_one, Nat.cast_one]
      rw [hc]; linarith
    · have := s_lower hγ0 hγ1 hv (i + 1) (by omega)
      have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [hx, hc]; push_cast at this ⊢
      nlinarith
  have hspow : c ^ (1 + γ) * x ^ (1 + γ) ≤ s ^ (1 + γ) := by
    rw [← Real.mul_rpow hcpos.le hxpos.le]
    exact Real.rpow_le_rpow (by positivity) hslow (by linarith)
  have hD := (D_bounds hγ0 hγ1 hspos hxpos).2.2
  have hDS : DS γ v (i + 1) = γ * s ^ (1 - γ) / (1 - γ) + x * s ^ (-γ) - x ^ (1 - γ) / (1 - γ) := by
    simp only [DS, hs, hx]
  have hDnn := (D_bounds hγ0 hγ1 hspos hxpos).1
  rw [hDS]
  have hxγ : 0 < x ^ (γ - 1) := by positivity
  have hcx : 0 < c ^ (1 + γ) * x ^ (1 + γ) := by positivity
  have hD2 : γ * (s - x) ^ 2 / ((1 - γ) * s ^ (1 + γ)) ≤
      γ * (A' ^ 2 * x ^ ((1 : ℝ) / 2)) / ((1 - γ) * (c ^ (1 + γ) * x ^ (1 + γ))) := by
    gcongr
  have hfin : x ^ (γ - 1) * (γ * (A' ^ 2 * x ^ ((1 : ℝ) / 2)) /
      ((1 - γ) * (c ^ (1 + γ) * x ^ (1 + γ)))) =
      γ * A' ^ 2 / ((1 - γ) * c ^ (1 + γ)) * (x ^ ((3 : ℝ) / 2))⁻¹ := by
    have hxe : x ^ (γ - 1) * x ^ ((1 : ℝ) / 2) * x ^ ((3 : ℝ) / 2) = x ^ (1 + γ) := by
      rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; ring
    have : 0 < x ^ ((3 : ℝ) / 2) := by positivity
    have : 0 < c ^ (1 + γ) := by positivity
    rw [← hxe]
    field_simp
  calc Real.Gamma ((i : ℝ) + 1 + γ) / Real.Gamma ((i : ℝ) + 2) *
        (γ * s ^ (1 - γ) / (1 - γ) + x * s ^ (-γ) - x ^ (1 - γ) / (1 - γ))
      ≤ x ^ (γ - 1) * (γ * s ^ (1 - γ) / (1 - γ) + x * s ^ (-γ) - x ^ (1 - γ) / (1 - γ)) :=
        mul_le_mul_of_nonneg_right hGr hDnn
    _ ≤ x ^ (γ - 1) * (γ * (A' ^ 2 * x ^ ((1 : ℝ) / 2)) /
          ((1 - γ) * (c ^ (1 + γ) * x ^ (1 + γ)))) := by
        gcongr; exact hD.trans hD2
    _ = _ := hfin

end

theorem solution (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (v : ℕ → ℝ) (hv : IsVSeq γ v) :
    ∃ L : ℝ, 0 < L ∧
      Tendsto (fun k : ℕ => (k : ℝ) ^ γ * (v k / (1 - γ) ^ γ - wSeq γ k)) atTop (nhds L) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  set t : ℕ → ℝ := fun i =>
    Real.Gamma ((i : ℝ) + 1 + γ) / Real.Gamma ((i : ℝ) + 2) * DS γ v (i + 1) with ht
  obtain ⟨K, hK⟩ := t_bound hγ0 hγ1 hv
  have hsum : Summable t := by
    refine Summable.of_nonneg_of_le (t_nonneg hγ0 hγ1 hv) hK ?_
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
  refine ⟨∑' i, t i, hsum.tsum_pos (t_nonneg hγ0 hγ1 hv) 0 (t_zero_pos hγ0 hγ1 hv), ?_⟩
  have hP : Tendsto (fun k : ℕ => ∑ i ∈ Finset.range k, t i) atTop (nhds (∑' i, t i)) :=
    hsum.hasSum.tendsto_sum_nat
  -- the Gamma prefactor tends to 1
  set r : ℕ → ℝ := fun k =>
    (k : ℝ) ^ γ * Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ) with hr
  have hr1 : Tendsto r atTop (nhds 1) := by
    have hlow : Tendsto (fun k : ℕ => ((k : ℝ) / ((k : ℝ) + 1)) ^ γ) atTop (nhds 1) := by
      have := (tendsto_natCast_div_add_atTop (1 : ℝ)).rpow_const (p := γ) (Or.inl one_ne_zero)
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      exact (gamma_shift_bounds hγ0 hγ1 hkpos).1
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
      exact (gamma_shift_bounds hγ0 hγ1 hkpos).2
  have hprod := hr1.mul hP
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hes := e_sum hγ0 hγ1 hv k
  simp only [ht] at hes ⊢
  rw [← hes, hr]
  have hk0 : k ≠ 0 := by omega
  simp only [eS, if_neg hk0]
  have hG1 : 0 < Real.Gamma ((k : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hG2 : 0 < Real.Gamma ((k : ℝ) + 1 + γ) := Real.Gamma_pos_of_pos (by positivity)
  field_simp
