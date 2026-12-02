-- Prove2me | solution 1 for SmoothAmbEq.Gaussian.lemma_D_1_gronwall_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:49:30.293892+00:00
-- url     : https://prove2.me/submissions/cf205108-1420-408f-aea1-21169ab3d5d5

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Theorems.hex_dc.hex_ff.Thm_Gronwall_willett_sqrt

open MeasureTheory Set Filter
open SmoothAmbEq.Gaussian

namespace D1G

lemma poly_le_exp {q c : ℝ} (hq : 0 ≤ q) (hc : 0 < c) :
    ∃ K > (0 : ℝ), ∀ z : ℝ, |z| ^ q ≤ K * Real.exp (c * z ^ 2) := by
  set n := ⌈q / 2⌉₊ with hn
  refine ⟨1 + (n.factorial : ℝ) / c ^ n, by positivity, fun z => ?_⟩
  have hE1 : 1 ≤ Real.exp (c * z ^ 2) := Real.one_le_exp (by positivity)
  have hKE : Real.exp (c * z ^ 2) ≤ (1 + (n.factorial : ℝ) / c ^ n) * Real.exp (c * z ^ 2) := by
    have : 0 ≤ (n.factorial : ℝ) / c ^ n * Real.exp (c * z ^ 2) := by positivity
    linarith
  rcases le_total |z| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg z) h hq
    linarith
  · have hq2 : q ≤ ((2 * n : ℕ) : ℝ) := by
      have := Nat.le_ceil (q / 2)
      push_cast; linarith
    have h1 : |z| ^ q ≤ |z| ^ (((2 * n : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le h hq2
    rw [Real.rpow_natCast, pow_mul, sq_abs] at h1
    have h2 := Real.pow_div_factorial_le_exp (x := c * z ^ 2) (by positivity) n
    have hcn : 0 < c ^ n := by positivity
    have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h3 : (z ^ 2) ^ n ≤ (n.factorial : ℝ) / c ^ n * Real.exp (c * z ^ 2) := by
      rw [mul_pow, div_le_iff₀ hf] at h2
      rw [div_mul_eq_mul_div, le_div_iff₀ hcn]
      nlinarith
    have : 0 ≤ Real.exp (c * z ^ 2) := (Real.exp_pos _).le
    nlinarith

lemma sq_add_le {a c : ℝ} (ha : 0 ≤ a) : (Real.sqrt a + c) ^ 2 ≤ 2 * a + 2 * c ^ 2 := by
  have h := Real.sq_sqrt ha
  nlinarith [sq_nonneg (Real.sqrt a - c)]

theorem gronwall_step (M : Model) (p ε C₅ : ℝ) (hp : 2 ≤ p) (hε : 0 < ε) (hC₅ : 0 < C₅) :
    ∃ C' > (0 : ℝ), ∀ x z β t τ : ℝ, t ≤ τ → τ ≤ t + M.T → ∀ m : ℝ → ℝ,
      (∀ s ∈ Icc t τ, 0 ≤ m s) → IntegrableOn (fun u => Real.sqrt (m u)) (Icc t τ) →
      (∀ s ∈ Icc t τ, m s ≤ C₅ * |x| ^ p
          + C₅ * (|z| ^ p + 1) * Real.exp (ε / 2 * z ^ 2 + 3 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2)
          + C₅ * (|z| ^ p + 1) * ∫ u in t..s, Real.sqrt (m u)) →
      ∀ s ∈ Icc t τ, m s ≤ 2 * C₅ * |x| ^ p
          + C' * Real.exp (ε * z ^ 2 + 3 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2) := by
  obtain ⟨K, hK, hKz⟩ := poly_le_exp (q := p) (c := ε / 2) (by linarith) (by positivity)
  have hT := M.hT
  refine ⟨2 * C₅ * (K + 1) + C₅ ^ 2 * M.T ^ 2 * (K + 1) ^ 2 / 2, by positivity, ?_⟩
  intro x z β t τ htτ hτT m hm0 hmi hm s hs
  set B := 3 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  set Z := |z| ^ p + 1 with hZ
  have hZ1 : 1 ≤ Z := by have := Real.rpow_nonneg (abs_nonneg z) p; linarith
  set e := Real.exp (ε / 2 * z ^ 2) with he
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity)
  have hZe : Z ≤ (K + 1) * e := by have := hKz z; linarith
  set G := Real.exp (ε / 2 * z ^ 2 + B) with hG
  have hG0 : 0 ≤ G := (Real.exp_pos _).le
  set a := C₅ * |x| ^ p + C₅ * Z * G with ha
  have ha0 : 0 ≤ a := by have := Real.rpow_nonneg (abs_nonneg x) p; positivity
  set b := C₅ * Z with hb
  have hb0 : 0 ≤ b := by positivity
  have hW := Gronwall.willett_sqrt (u := m) (a := a) (b := b) (t := t) (τ := τ) ha0 hb0 hm0 hmi
    (fun s hs => by have := hm s hs; simp only [ha, hb]; linarith) s hs
  have hst0 : 0 ≤ s - t := by linarith [hs.1]
  have hstT : s - t ≤ M.T := by linarith [hs.2]
  have hc : (b / 2 * (s - t)) ^ 2 ≤ b ^ 2 * M.T ^ 2 / 4 := by
    have h1 : b / 2 * (s - t) ≤ b / 2 * M.T := mul_le_mul_of_nonneg_left hstT (by positivity)
    have h2 : 0 ≤ b / 2 * (s - t) := by positivity
    have := pow_le_pow_left₀ h2 h1 2
    nlinarith
  have h1 := sq_add_le (c := b / 2 * (s - t)) ha0
  -- exponential bookkeeping
  set F := Real.exp (ε * z ^ 2 + B) with hF
  have hGe : G = e * Real.exp B := by rw [hG, he, Real.exp_add]
  have hFe : F = e * e * Real.exp B := by
    rw [hF, he, ← Real.exp_add, ← Real.exp_add]; ring_nf
  have hB1 : 1 ≤ Real.exp B := Real.one_le_exp hB0
  have hZG : Z * G ≤ (K + 1) * F := by
    rw [hGe, hFe]
    have h4 := mul_le_mul_of_nonneg_right hZe (by positivity : 0 ≤ e * Real.exp B)
    have h5 : (K + 1) * e * (e * Real.exp B) = (K + 1) * (e * e * Real.exp B) := by ring
    linarith
  have hZ2 : Z ^ 2 ≤ (K + 1) ^ 2 * F := by
    have h2 : Z ^ 2 ≤ ((K + 1) * e) ^ 2 := pow_le_pow_left₀ (by linarith) hZe 2
    rw [hFe]
    have : ((K + 1) * e) ^ 2 = (K + 1) ^ 2 * (e * e) := by ring
    rw [this] at h2
    have h3 : (K + 1) ^ 2 * (e * e) ≤ (K + 1) ^ 2 * (e * e) * Real.exp B :=
      le_mul_of_one_le_right (by positivity) hB1
    have h5 : (K + 1) ^ 2 * (e * e) * Real.exp B = (K + 1) ^ 2 * (e * e * Real.exp B) := by ring
    linarith
  have hfin : 2 * a + 2 * (b ^ 2 * M.T ^ 2 / 4)
      ≤ 2 * C₅ * |x| ^ p + (2 * C₅ * (K + 1) + C₅ ^ 2 * M.T ^ 2 * (K + 1) ^ 2 / 2) * F := by
    simp only [ha, hb]
    have k1 := mul_le_mul_of_nonneg_left hZG (by positivity : (0 : ℝ) ≤ 2 * C₅)
    have k2 := mul_le_mul_of_nonneg_left hZ2 (by positivity : (0 : ℝ) ≤ C₅ ^ 2 * M.T ^ 2 / 2)
    linarith
  linarith

end D1G

open SmoothAmbEq.Gaussian in
theorem solution (M : Model) (p ε C₅ : ℝ) (hp : 2 ≤ p) (hε : 0 < ε)
    (hC₅ : 0 < C₅) :
    ∃ C' > (0 : ℝ), ∀ x z β t τ : ℝ, t ≤ τ → τ ≤ t + M.T → ∀ m : ℝ → ℝ,
      (∀ s ∈ Icc t τ, 0 ≤ m s) → IntegrableOn (fun u => Real.sqrt (m u)) (Icc t τ) →
      (∀ s ∈ Icc t τ, m s ≤ C₅ * |x| ^ p
          + C₅ * (|z| ^ p + 1) * Real.exp (ε / 2 * z ^ 2 + 3 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2)
          + C₅ * (|z| ^ p + 1) * ∫ u in t..s, Real.sqrt (m u)) →
      ∀ s ∈ Icc t τ, m s ≤ 2 * C₅ * |x| ^ p
          + C' * Real.exp (ε * z ^ 2 + 3 * M.σ₀ ^ 4 * (M.ζ M.T ^ 2)⁻¹ * β ^ 2) :=
  D1G.gronwall_step M p ε C₅ hp hε hC₅
