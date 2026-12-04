-- Prove2me | solution 1 for TemporalVoter.Supplement.theorem_4_7
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T11:50:47.318351+00:00
-- url     : https://prove2.me/submissions/f67e3cb4-140a-4e96-adc2-4eb87892080a

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Theorems.hex_26.hex_c7.Thm_TemporalVoter_Supplement_regular_ring_survival

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ENNReal
open TemporalVoter TemporalVoter.Supplement

private def groups (d : ℕ) := (d + 1) / 2

private def ringLength (d x : ℕ) := 2 * (x / (2 * groups d) + 1)

/-- The even number of blocks used for a prescribed vertex scale and an odd degree. -/
private theorem ring_parameter_bounds (Γ d x : ℕ) (hΓ : 0 < Γ) (hd : Odd d) (hx : 400 ≤ x)
    (hlog : 5 * (Γ : ℝ) ≤ Real.log (x : ℝ))
    (hdeg : (d : ℝ) ≤ Real.sqrt (x : ℝ) / Real.log (x : ℝ)) :
    let k := groups d
    let z := ringLength d x
    0 < k ∧ 2 * k - 1 = d ∧ 2 ∣ z ∧ 20 ≤ z ∧ x ≤ k * z ∧ k * z ≤ 2 * x ∧
      (x : ℝ) / d ≤ z ∧ (z : ℝ) ≤ 4 * x / d ∧
      (10 : ℝ) * Γ * k * Real.log (z : ℝ) ≤ 4 * z := by
  dsimp only
  let k := groups d
  let z := ringLength d x
  change 0 < k ∧ 2 * k - 1 = d ∧ 2 ∣ z ∧ 20 ≤ z ∧ x ≤ k * z ∧ k * z ≤ 2 * x ∧
    (x : ℝ) / d ≤ z ∧ (z : ℝ) ≤ 4 * x / d ∧ (10 : ℝ) * Γ * k * Real.log (z : ℝ) ≤ 4 * z
  have hk : 0 < k := by dsimp [k, groups]; have := hd.pos; omega
  have hdk : d = 2 * k - 1 := by
    obtain ⟨a, ha⟩ := hd
    dsimp [k, groups]
    omega
  have hkd : k ≤ d := by omega
  have hd2k : d ≤ 2 * k := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd.pos
  have hkdR : (k : ℝ) ≤ d := by exact_mod_cast hkd
  have hd2kR : (d : ℝ) ≤ 2 * k := by exact_mod_cast hd2k
  have hxR : (400 : ℝ) ≤ x := by exact_mod_cast hx
  have hΓR : (1 : ℝ) ≤ Γ := by exact_mod_cast hΓ
  have hlog_pos : 0 < Real.log (x : ℝ) := by linarith
  have hlog_one : 1 ≤ Real.log (x : ℝ) := by linarith
  have hklog : (k : ℝ) * Real.log (x : ℝ) ≤ Real.sqrt (x : ℝ) :=
    (mul_le_mul_of_nonneg_right hkdR hlog_pos.le).trans ((le_div_iff₀ hlog_pos).mp hdeg)
  have hksqrt : (k : ℝ) ≤ Real.sqrt (x : ℝ) := by
    have hkle : (k : ℝ) ≤ k * Real.log (x : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog_one hkR.le
    exact hkle.trans hklog
  have hsqrt20 : (20 : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 20)]
    exact Real.sqrt_le_sqrt (show (20 : ℝ) ^ 2 ≤ (x : ℝ) by norm_num only [show (20 : ℝ) ^ 2 = 400 by norm_num]; exact hxR)
  have hkxR : 20 * (k : ℝ) ≤ x := by
    calc
      _ ≤ 20 * Real.sqrt (x : ℝ) := mul_le_mul_of_nonneg_left hksqrt (by norm_num)
      _ ≤ Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) :=
        mul_le_mul_of_nonneg_right hsqrt20 (Real.sqrt_nonneg _)
      _ = _ := Real.mul_self_sqrt (by linarith)
  have hkx : 20 * k ≤ x := by exact_mod_cast hkxR
  have hquot := Nat.mod_add_div x (2 * k)
  have hrem := Nat.mod_lt x (show 0 < 2 * k by omega)
  have hn_eq : k * z = (2 * k) * (x / (2 * k)) + 2 * k := by dsimp [z, ringLength, k]; ring
  have hxz : x ≤ k * z := by omega
  have hzx : k * z ≤ 2 * x := by omega
  have hz20 : 20 ≤ z := by
    apply Nat.le_of_mul_le_mul_left _ hk
    calc
      k * 20 = 20 * k := Nat.mul_comm ..
      _ ≤ x := hkx
      _ ≤ _ := hxz
  have hzR : (0 : ℝ) < z := by exact_mod_cast (show 0 < z by omega)
  have hxzR : (x : ℝ) ≤ k * z := by exact_mod_cast hxz
  have hzxR : (k : ℝ) * z ≤ 2 * x := by exact_mod_cast hzx
  have hzl : (x : ℝ) / d ≤ z := (div_le_iff₀ hdR).2
    (hxzR.trans (by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hkdR hzR.le))
  have hzu : (z : ℝ) ≤ 4 * x / d := by
    apply (le_div_iff₀ hdR).2
    calc
      _ ≤ (2 * (k : ℝ)) * z := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hd2kR hzR.le
      _ ≤ _ := by linarith
  have hlogz : Real.log (z : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have hz_le : (z : ℝ) ≤ 2 * x := by
      have hzk : (z : ℝ) ≤ k * z := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ k by exact_mod_cast hk) hzR.le
      exact hzk.trans hzxR
    have hzx2 : (z : ℝ) ≤ (x : ℝ) ^ 2 := hz_le.trans (by nlinarith [mul_nonneg (show 0 ≤ (x : ℝ) - 2 by linarith) (show 0 ≤ (x : ℝ) by positivity)])
    simpa [Real.log_pow] using Real.log_le_log hzR hzx2
  have hklog_sq : (k : ℝ) ^ 2 * Real.log (x : ℝ) ^ 2 ≤ x := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hkR.le hlog_pos.le) hklog 2
    rwa [mul_pow, Real.sq_sqrt (by linarith)] at hsq
  have hΓk : 5 * (Γ : ℝ) * (k : ℝ) ^ 2 * Real.log (x : ℝ) ≤ x := by
    calc
      _ = (5 * (Γ : ℝ)) * ((k : ℝ) ^ 2 * Real.log (x : ℝ)) := by ring
      _ ≤ Real.log (x : ℝ) * ((k : ℝ) ^ 2 * Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog (mul_nonneg (sq_nonneg _) hlog_pos.le)
      _ = (k : ℝ) ^ 2 * Real.log (x : ℝ) ^ 2 := by ring
      _ ≤ x := hklog_sq
  have hwindow : (10 : ℝ) * Γ * k * Real.log (z : ℝ) ≤ 4 * z := by
    apply le_of_mul_le_mul_right _ hkR
    calc
      _ ≤ ((10 : ℝ) * Γ * k * (2 * Real.log (x : ℝ))) * k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogz (by positivity)) hkR.le
      _ = 4 * (5 * (Γ : ℝ) * (k : ℝ) ^ 2 * Real.log (x : ℝ)) := by ring
      _ ≤ 4 * x := mul_le_mul_of_nonneg_left hΓk (by norm_num)
      _ ≤ _ := by linarith
  exact ⟨hk, hdk.symm, ⟨x / (2 * k) + 1, rfl⟩, hz20, hxz, hzx, hzl, hzu, hwindow⟩

theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ d : ℕ → ℕ, (∀ x, Odd (d x)) →
      (∀ x : ℕ, 2 ≤ x → (d x : ℝ) ≤ Real.sqrt x / Real.log x) →
      ∃ (φ : ℕ → ℝ) (Δ : ℕ → ℕ),
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ x ≥ N₀,
          C₁ * d x / x ≤ φ x ∧ φ x ≤ C₂ * d x / x) ∧
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ x ≥ N₀,
          C₁ * x / d x ≤ (Δ x : ℝ) ∧ (Δ x : ℝ) ≤ C₂ * x / d x) ∧
        ∀ N : ℕ, ∃ x : ℕ, N ≤ x ∧ ∃ n : ℕ, ∃ T : TemporalGraph (Fin n),
          ((∀ v, T.d v = d x) ∧ x ≤ n ∧ n ≤ 2 * x) ∧
          windowAvgCond T (Δ x) (φ x) ∧
          ∃ σ₀ : Fin n → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 σ₀
            {ω | ∀ t : ℕ, (t : ℝ) ≤ c * x * Δ x / (d x * φ x) → ¬ IsConsensus (ω t)} := by
  obtain ⟨Γ, hΓ, hΓring⟩ := regular_ring_survival
  refine ⟨1 / 2000, by norm_num, ?_⟩
  intro d hodd hbound
  obtain ⟨A, hA⟩ := exists_nat_ge (Real.exp (5 * (Γ : ℝ)))
  let N₀ := max 400 A
  let z (x : ℕ) := ringLength (d x) x
  let p (x : ℕ) : ℝ := 1 / (12 * (z x : ℝ))
  let L (x : ℕ) : ℕ := 12 * z x
  have hparams (x : ℕ) (hx : N₀ ≤ x) := ring_parameter_bounds Γ (d x) x hΓ (hodd x)
    (show 400 ≤ x from (le_max_left 400 A).trans hx)
    (show 5 * (Γ : ℝ) ≤ Real.log (x : ℝ) from by
      have hxA : (A : ℝ) ≤ x := by exact_mod_cast (show A ≤ x from (le_max_right 400 A).trans hx)
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hA.trans hxA))
    (hbound x (show 2 ≤ x from (by decide : 2 ≤ 400).trans ((le_max_left 400 A).trans hx)))
  have ratios (x : ℕ) (hx : N₀ ≤ x) :
      (x : ℝ) / d x ≤ z x ∧ (z x : ℝ) ≤ 4 * x / d x := by
    obtain ⟨_, _, _, _, _, _, hl, hu, _⟩ := hparams x hx
    exact ⟨hl, hu⟩
  have dpos (x : ℕ) : 0 < (d x : ℝ) := by exact_mod_cast (hodd x).pos
  have zpos (x : ℕ) (hx : N₀ ≤ x) : 0 < (z x : ℝ) := by
    obtain ⟨_, _, _, hz, _⟩ := hparams x hx
    exact_mod_cast (show 0 < z x from (by decide : 0 < 20).trans_le hz)
  have xpos (x : ℕ) (hx : N₀ ≤ x) : 0 < (x : ℝ) := by
    exact_mod_cast (show 0 < x from (by decide : 0 < 400).trans_le ((le_max_left 400 A).trans hx))
  refine ⟨p, L, ⟨1 / 48, 1 / 12, by norm_num, by norm_num, N₀, ?_⟩,
    ⟨12, 48, by norm_num, by norm_num, N₀, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨hl, hu⟩ := ratios x hx
    have hpz := zpos x hx
    have hpx := xpos x hx
    have hpd := dpos x
    constructor
    · calc
        (1 / 48 : ℝ) * d x / x = 1 / (48 * ((x : ℝ) / d x)) := by field_simp
        _ ≤ p x := by
          apply div_le_div_of_nonneg_left (by norm_num) (by change 0 < 12 * (z x : ℝ); positivity)
          rw [mul_div_assoc] at hu
          linarith
    · calc
        p x ≤ (1 : ℝ) / (12 * ((x : ℝ) / d x)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          linarith
        _ = (1 / 12 : ℝ) * d x / x := by field_simp
  · intro x hx
    obtain ⟨hl, hu⟩ := ratios x hx
    rw [mul_div_assoc] at hu
    simp only [L, Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc]
    constructor <;> linarith
  · intro N
    let x := max N N₀
    have hx : N₀ ≤ x := le_max_right ..
    let k := groups (d x)
    obtain ⟨hk, hdk, hz, hz20, hn₁, hn₂, hl, _, hT⟩ := hparams x hx
    obtain ⟨T, hdT, havg, σ, hs⟩ := hΓring k (z x) hk hz hz20 hT
    refine ⟨x, le_max_left .., k * z x, T, ⟨fun v => (hdT v).trans hdk, hn₁, hn₂⟩,
      havg, σ, hs.trans (MeasureTheory.measure_mono ?_)⟩
    intro ω hω t ht
    apply hω t
    refine ht.trans ?_
    have hpz := zpos x hx
    have hpd := dpos x
    calc
      (1 / 2000 : ℝ) * x * L x / (d x * p x) =
          (144 / 2000 : ℝ) * ((x : ℝ) / d x) * (z x : ℝ) ^ 2 := by
        simp only [L, p, Nat.cast_mul, Nat.cast_ofNat]
        field_simp <;> ring
      _ ≤ (144 / 2000 : ℝ) * (z x : ℝ) * (z x : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by norm_num)) (by positivity)
      _ = (144 / 2000 : ℝ) * (z x : ℝ) ^ 3 := by ring
      _ ≤ (13 : ℝ)⁻¹ * (z x : ℝ) ^ 3 := by
        exact mul_le_mul_of_nonneg_right (show (144 / 2000 : ℝ) ≤ (13 : ℝ)⁻¹ by norm_num)
          (pow_nonneg hpz.le _)
      _ = _ := by ring
