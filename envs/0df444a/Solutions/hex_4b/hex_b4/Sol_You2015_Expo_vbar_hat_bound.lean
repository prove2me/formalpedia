-- Prove2me | solution 1 for You2015.Expo.vbar_hat_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T02:16:14.908149+00:00
-- url     : https://prove2.me/submissions/19f02ede-4004-420a-b9de-d2c0387d8a51

import Mathlib
import Theorems.hex_7e.hex_f8.Thm_You2015_Expo_sampling_error_moment_bound_corrected
import Definitions.hex_8c.hex_a8.Def_You2015_Shared_Basis
import Definitions.hex_05.hex_ad.Def_You2015_Shared_Ito
import Definitions.hex_3a.hex_4f.Def_You2015_Shared_Solution
import Definitions.hex_f8.hex_a6.Def_You2015_Expo_Assumptions
import Definitions.hex_d4.hex_83.Def_You2015_Expo_Constants

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal


namespace You2015.Expo.VH

theorem vh_delta_ge (τ : ℝ≥0) (hτ : 0 < τ) (t : ℝ≥0) :
    (t : ℝ) - τ ≤ (You2015.Shared.delta τ t : ℝ) := by
  unfold You2015.Shared.delta
  have h1 : t / τ < ⌊t / τ⌋₊ + 1 := Nat.lt_floor_add_one _
  have h3 : t < (⌊t / τ⌋₊ + 1) * τ := by rwa [div_lt_iff₀ hτ] at h1
  have h4 : (t : ℝ) < ((⌊t / τ⌋₊ : ℝ≥0) + 1 : ℝ≥0) * τ := by exact_mod_cast h3
  push_cast at h4 ⊢
  linarith

theorem vh_delta_le {τ : ℝ≥0} (t : ℝ≥0) : (You2015.Shared.delta τ t : ℝ) ≤ t := by
  have : You2015.Shared.delta τ t ≤ t := by
    unfold You2015.Shared.delta
    rcases eq_or_ne τ 0 with h | h
    · simp [h]
    · calc (⌊t / τ⌋₊ : ℝ≥0) * τ ≤ (t / τ) * τ := by
            gcongr; exact Nat.floor_le (by positivity)
        _ = t := div_mul_cancel₀ t h
  exact_mod_cast this

theorem vh_of1 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal (a * b * c + a * b * d * b) =
      ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal c
        + ENNReal.ofReal a * ENNReal.ofReal b * ENNReal.ofReal d * ENNReal.ofReal b := by
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul ha]

theorem vh_of2 {k c d : ℝ} (hk : 0 ≤ k) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ENNReal.ofReal (k + c * d) = ENNReal.ofReal k + ENNReal.ofReal c * ENNReal.ofReal d := by
  rw [ENNReal.ofReal_add hk (by positivity), ENNReal.ofReal_mul hc]

end You2015.Expo.VH

open You2015.Expo

theorem solution
    {n m N : ℕ} (Γ : Matrix (Fin N) (Fin N) ℝ) (hΓ : You2015.Shared.IsGenerator Γ)
    (f u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Fin N → ℝ≥0 → Fin m → EuclideanSpace ℝ (Fin n))
    (K₁ K₂ K₃ : ℝ) (h21 : Assumption21 f g K₁ K₂) (h22 : Assumption22 u K₃)
    (lam₁ : ℝ) (hl1 : 0 < lam₁)
    (τ : ℝ≥0) (hτ : 0 < τ) (hτK₃ : (τ : ℝ) ≤ 1 / (4 * K₃))
    (x₀ : EuclideanSpace ℝ (Fin n)) (r₀ : Fin N)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (S : You2015.Shared.HybridSetup P m N Γ r₀) (x : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n))
    (hx : You2015.Shared.SolvesSampledHybridSDE S f u g τ x₀ x) :
    ∀ z : ℝ≥0, 2 * τ ≤ z →
      ENNReal.ofReal (theta K₃ lam₁) * ∫⁻ s in Set.Icc ((z : ℝ) - τ) z, ∫⁻ v in Set.Icc s (z : ℝ),
          (ENNReal.ofReal (2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2) * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
            + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
              ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P)
        ≤ ENNReal.ofReal (H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ)
          * ∫⁻ y in Set.Icc ((z : ℝ) - 2 * τ) z, ∫⁻ ω, ‖x y.toNNReal ω‖ₑ ^ 2 ∂P := by
  intro z hz
  have hK3 : 0 < K₃ := h22.1
  have hτr : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hz' : 2 * (τ : ℝ) ≤ z := by exact_mod_cast hz
  have hτK : (τ : ℝ) * K₃ ≤ 1 / 4 := by
    have h := hτK₃
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hD : 0 < 1 - 6 * (τ : ℝ) ^ 2 * K₃ ^ 2 := by
    have h0 : 0 ≤ (τ : ℝ) * K₃ := by positivity
    have : ((τ : ℝ) * K₃) ^ 2 ≤ 1 / 16 := by nlinarith
    nlinarith
  have hth : 0 ≤ theta K₃ lam₁ := by unfold theta; positivity
  have hsmb := sampling_error_moment_bound_corrected Γ hΓ f u g K₁ K₂ K₃ h21 h22 τ hτ hτK₃ x₀ r₀ P S x hx
  set k : ℝ := 2 * τ * (K₁ ^ 2 + 2 * K₃ ^ 2) + K₂ ^ 2 with hk
  set cA : ℝ := 3 * (τ * K₁ ^ 2 + K₂ ^ 2) / (1 - 6 * τ ^ 2 * K₃ ^ 2) with hcA
  set cB : ℝ := 6 * τ ^ 2 * K₃ ^ 2 / (1 - 6 * τ ^ 2 * K₃ ^ 2) with hcB
  have hk0 : 0 ≤ k := by positivity
  have hcA0 : 0 ≤ cA := by positivity
  have hcB0 : 0 ≤ cB := by positivity
  set I : ℝ≥0∞ := ∫⁻ y in Set.Icc ((z : ℝ) - 2 * τ) z, ∫⁻ ω, ‖x y.toNNReal ω‖ₑ ^ 2 ∂P with hI
  set α : ℝ := k + 4 * τ * K₃ ^ 2 * cB with hα
  set β : ℝ := 4 * τ * K₃ ^ 2 * cA with hβ
  have hα0 : 0 ≤ α := by positivity
  have hβ0 : 0 ≤ β := by positivity
  have hpt : ∀ v ∈ Set.Icc ((z : ℝ) - τ) z,
      ENNReal.ofReal k * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
        + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
          ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P
      ≤ ENNReal.ofReal α * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P + ENNReal.ofReal β * I := by
    intro v hv
    have hv0 : 0 ≤ v := by linarith [hv.1]
    have hs := hsmb v.toNNReal
    have hcoe : ((v.toNNReal : ℝ≥0) : ℝ) = v := Real.coe_toNNReal v hv0
    have hsub : Set.Icc (You2015.Shared.delta τ v.toNNReal : ℝ) (v.toNNReal : ℝ)
        ⊆ Set.Icc ((z : ℝ) - 2 * τ) z := by
      intro y hy
      have h1 := VH.vh_delta_ge τ hτ v.toNNReal
      rw [hcoe] at h1 hy
      exact ⟨by linarith [hy.1, hv.1], hy.2.trans hv.2⟩
    have hint : ∫⁻ y in Set.Icc (You2015.Shared.delta τ v.toNNReal : ℝ) (v.toNNReal : ℝ),
        ∫⁻ ω, ‖x y.toNNReal ω‖ₑ ^ 2 ∂P ≤ I := lintegral_mono_set hsub
    have hs' : ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal cA * I + ENNReal.ofReal cB * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P :=
      hs.trans (add_le_add (mul_le_mul' le_rfl hint) le_rfl)
    calc ENNReal.ofReal k * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
            ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P
        ≤ ENNReal.ofReal k * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
          + ENNReal.ofReal (4 * τ * K₃ ^ 2) * (ENNReal.ofReal cA * I
            + ENNReal.ofReal cB * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P) := by gcongr
      _ = ENNReal.ofReal α * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P + ENNReal.ofReal β * I := by
        rw [hα, hβ, VH.vh_of2 hk0 (by positivity) hcB0,
          ENNReal.ofReal_mul (p := 4 * (τ : ℝ) * K₃ ^ 2) (q := cA) (by positivity)]
        ring
  set Fv : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal k * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P
        + ENNReal.ofReal (4 * τ * K₃ ^ 2) *
          ∫⁻ ω, ‖x v.toNNReal ω - x (You2015.Shared.delta τ v.toNNReal) ω‖ₑ ^ 2 ∂P with hFv
  have hC : ∫⁻ v in Set.Icc ((z : ℝ) - τ) z, Fv v
      ≤ ENNReal.ofReal α * I + ENNReal.ofReal β * I * ENNReal.ofReal τ := by
    calc ∫⁻ v in Set.Icc ((z : ℝ) - τ) z, Fv v
        ≤ ∫⁻ v in Set.Icc ((z : ℝ) - τ) z,
            (ENNReal.ofReal α * ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P + ENNReal.ofReal β * I) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = ENNReal.ofReal α * (∫⁻ v in Set.Icc ((z : ℝ) - τ) z, ∫⁻ ω, ‖x v.toNNReal ω‖ₑ ^ 2 ∂P)
            + ENNReal.ofReal β * I * ENNReal.ofReal τ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Icc,
            show (z : ℝ) - ((z : ℝ) - τ) = τ by ring]
      _ ≤ _ := by
          refine add_le_add (mul_le_mul' le_rfl ?_) le_rfl
          exact lintegral_mono_set (Set.Icc_subset_Icc_left (by linarith))
  have hout : ∫⁻ s in Set.Icc ((z : ℝ) - τ) z, ∫⁻ v in Set.Icc s (z : ℝ), Fv v
      ≤ ENNReal.ofReal τ * (ENNReal.ofReal α * I + ENNReal.ofReal β * I * ENNReal.ofReal τ) := by
    calc ∫⁻ s in Set.Icc ((z : ℝ) - τ) z, ∫⁻ v in Set.Icc s (z : ℝ), Fv v
        ≤ ∫⁻ s in Set.Icc ((z : ℝ) - τ) z, ∫⁻ v in Set.Icc ((z : ℝ) - τ) z, Fv v :=
          setLIntegral_mono' measurableSet_Icc (fun s hs =>
            lintegral_mono_set (Set.Icc_subset_Icc_left hs.1))
      _ = ENNReal.ofReal τ * ∫⁻ v in Set.Icc ((z : ℝ) - τ) z, Fv v := by
          rw [setLIntegral_const, Real.volume_Icc, mul_comm]
          congr 2; ring
      _ ≤ _ := by gcongr
  have hH : H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ
      = theta K₃ lam₁ * τ * α + theta K₃ lam₁ * τ * β * τ := by
    rw [hα, hβ, hcA, hcB, hk]
    unfold H1 H2
    field_simp
    ring
  calc ENNReal.ofReal (theta K₃ lam₁) * ∫⁻ s in Set.Icc ((z : ℝ) - τ) z,
        ∫⁻ v in Set.Icc s (z : ℝ), Fv v
      ≤ ENNReal.ofReal (theta K₃ lam₁) *
          (ENNReal.ofReal τ * (ENNReal.ofReal α * I + ENNReal.ofReal β * I * ENNReal.ofReal τ)) := by
        gcongr
    _ = ENNReal.ofReal (H1 K₁ K₂ K₃ lam₁ τ + τ * H2 K₁ K₂ K₃ lam₁ τ) * I := by
        rw [hH, VH.vh_of1 hth hτr.le hα0 hβ0]
        ring
