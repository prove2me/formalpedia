-- Prove2me | solution 1 for FoundationsML.MultiClass.weston_watkins_gaussian_data_dependent_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:55:09.123484+00:00
-- url     : https://prove2.me/submissions/e1ec03ad-5879-4a01-b069-9f86bf5d9aad

import Mathlib
import Theorems.hex_a5.hex_3b.Thm_FoundationsML_MultiClass_lp_norm_mcsvm_data_dependent_bound_measurable
import Theorems.hex_1b.hex_82.Thm_FoundationsML_MultiClass_multiclass_loss_lipschitz_constants_examples

open MeasureTheory ProbabilityTheory Finset

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 2 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ) (hanti : Antitone ℓ)
    (hlipℓ : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => ∑ j, ℓ (t y - t j)
    let H : Set (EuclideanSpace ℝ (Fin d) → Fin c → ℝ) :=
      {h | ∃ w : Fin c → EuclideanSpace ℝ (Fin d), (∑ j, ‖w j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Λ ∧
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
          (2 * Lℓ * c)}).toReal := by
  intro Ψ H hb hm hΦ hghost hrad δ hδ hδ1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hLD := FoundationsML.MultiClass.multiclass_loss_lipschitz_constants_examples c hc
  have hne : ∀ y : Fin c, (univ.erase y).Nonempty := fun y =>
    Finset.card_pos.1 (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  have hlip : ∀ y u v, |Ψ y u - Ψ y v| ≤
      (Lℓ * Real.sqrt c) * Real.sqrt (∑ j, (u j - v j) ^ 2) + (Lℓ * c) * |u y - v y| := by
    intro y u v
    have h := ((hLD y ℓ Lℓ hLℓ hanti hlipℓ (hne y)).2.2.1.1) u v
    simpa [Ψ] using h
  have hC3 := FoundationsML.MultiClass.lp_norm_mcsvm_data_dependent_bound_measurable hn (by omega) D 2 Λ
    le_rfl hΛ Ψ (Lℓ * Real.sqrt c) (Lℓ * c) (by positivity) (by positivity) hlip BΨ hBΨ
    hb hm hΦ hghost hrad δ hδ hδ1
  refine hC3.trans (le_of_eq ?_)
  congr 2; ext S; simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun h hh => ?_
  have e1 : (c : ℝ) ^ (1 - 1 / (2 : ℝ)) = Real.sqrt c := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have e2 : (c : ℝ) ^ (1 / 2 - 1 / (2 : ℝ)) = 1 := by norm_num
  have key : (Lℓ * Real.sqrt c) * (c : ℝ) ^ (1 - 1 / (2 : ℝ)) + (Lℓ * c) * (c : ℝ) ^ (1 / 2 - 1 / (2 : ℝ)) = (2 * Lℓ * c) := by
    rw [e1, e2]; linear_combination Lℓ * Real.mul_self_sqrt hc0.le
  rw [key]
