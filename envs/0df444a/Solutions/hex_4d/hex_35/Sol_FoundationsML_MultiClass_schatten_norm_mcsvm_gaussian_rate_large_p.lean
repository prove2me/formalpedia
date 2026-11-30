-- Prove2me | solution 1 for FoundationsML.MultiClass.schatten_norm_mcsvm_gaussian_rate_large_p
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:01:01.047714+00:00
-- url     : https://prove2.me/submissions/05932722-9de0-4a0b-ade7-44428f433428

import Mathlib
import Theorems.hex_d5.hex_8b.Thm_FoundationsML_MultiClass_schatten_norm_mcsvm_crammer_singer_gaussian_bound_measurable

open MeasureTheory ProbabilityTheory Finset Matrix

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (p Λ : ℝ) (hp : 2 < p) (hΛ : 0 ≤ Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (hne : ∀ y : Fin c, (univ.erase y).Nonempty)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => (univ.erase y).sup' (hne y) (fun j => ℓ (t y - t j))
    let mat : (Fin c → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin c) ℝ := fun w r j => w j r
    let sch : Matrix (Fin d) (Fin c) ℝ → ℝ := fun W =>
      (∑ k, ((isHermitian_conjTranspose_mul_self W).eigenvalues k) ^ (p / 2)) ^ (1 / p)
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), sch (mat w) ≤ Λ ∧
        h = fun x j => inner ℝ (w j) x}
    (∀ h ∈ H, ∀ x y, Ψ y (h x) ∈ Set.Icc 0 BΨ) →
    (∀ h ∈ H, Measurable (fun z : EuclideanSpace ℝ (Fin d) × Fin c => Ψ z.2 (h z.1))) →
    Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1)) '' H)) →
    Measurable (fun W : (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) ×
        (Fin n → EuclideanSpace ℝ (Fin d) × Fin c) =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (Ψ (W.2 i).2 (h (W.2 i).1) - Ψ (W.1 i).2 (h (W.1 i).1))) '' H)) →
    (∀ σ : Fin n → Bool, Measurable (fun S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c =>
      sSup ((fun h : EuclideanSpace ℝ (Fin d) → Fin c → ℝ => (1 / (n : ℝ)) *
        ∑ i, (if σ i then (1 : ℝ) else -1) * Ψ (S i).2 (h (S i).1)) '' H))) →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
    1 - δ ≤ (Measure.pi (fun _ : Fin n => D)
      {S : Fin n → EuclideanSpace ℝ (Fin d) × Fin c | ∀ h ∈ H, (∫ z, Ψ z.2 (h z.1) ∂D) -
        (1 / (n : ℝ)) * ∑ i, Ψ (S i).2 (h (S i).1) -
        3 * BΨ * Real.sqrt (Real.log (2 / δ) / (2 * n)) ≤
        2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (2 * Lℓ * (c : ℝ) ^ (1 - 1 / p))}).toReal := by
  intro Ψ mat sch H hb hm hΦ hghost hrad δ hδ hδ1
  have h18 := FoundationsML.MultiClass.schatten_norm_mcsvm_crammer_singer_gaussian_bound_measurable
    hn hc D p Λ (by linarith) hΛ ℓ Lℓ hLℓ hanti hlipℓ hne BΨ hBΨ hb hm hΦ hghost hrad δ hδ hδ1
  refine h18.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_))
  intro S hS h hh
  refine (hS h hh).trans (le_of_eq_of_le rfl ?_)
  have hnp : ¬ p ≤ 2 := not_le.2 hp
  rw [if_neg hnp]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have he : 0 ≤ 1 / 2 - 1 / p := by
    have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp
    linarith
  have hmin : (min (c : ℝ) (d : ℝ)) ^ (1 / 2 - 1 / p) ≤ (c : ℝ) ^ (1 / 2 - 1 / p) :=
    Real.rpow_le_rpow (le_min hc0.le (Nat.cast_nonneg d)) (min_le_left _ _) he
  have hsplit : (c : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt c = (c : ℝ) ^ (1 - 1 / p) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hc0]; congr 1; ring
  have hK : 0 ≤ 2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) := by positivity
  calc 2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
        (min (c : ℝ) (d : ℝ)) ^ (1 / 2 - 1 / p) * (2 * Lℓ * Real.sqrt c)
      = (2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) * (2 * Lℓ)) *
        ((min (c : ℝ) (d : ℝ)) ^ (1 / 2 - 1 / p) * Real.sqrt c) := by ring
    _ ≤ (2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) * (2 * Lℓ)) *
        ((c : ℝ) ^ (1 / 2 - 1 / p) * Real.sqrt c) := by
          gcongr
    _ = 2 * Λ * Real.sqrt Real.pi / n * Real.sqrt (∑ i, ‖(S i).1‖ ^ 2) *
          (2 * Lℓ * (c : ℝ) ^ (1 - 1 / p)) := by rw [hsplit]; ring
