-- Prove2me | solution 1 for FoundationsML.MultiClass.top_k_mcsvm_gaussian_data_dependent_bound_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:44:54.225159+00:00
-- url     : https://prove2.me/submissions/8488127b-cad4-46b3-b186-052d159ee1c5

import Mathlib
import Theorems.hex_a5.hex_3b.Thm_FoundationsML_MultiClass_lp_norm_mcsvm_data_dependent_bound_measurable
import Theorems.hex_5c.hex_99.Thm_FoundationsML_MultiClass_top_k_hinge_loss_lipschitz

open MeasureTheory ProbabilityTheory Finset

theorem solution {n c d : ℕ} (hn : 1 ≤ n) (hc : 1 ≤ c)
    (D : Measure (EuclideanSpace ℝ (Fin d) × Fin c)) [IsProbabilityMeasure D]
    (Λ : ℝ) (hΛ : 0 ≤ Λ) (k : ℕ) (hk : 1 ≤ k) (hkc : k ≤ c)
    (BΨ : ℝ) (hBΨ : 0 < BΨ) :
    let hS : (univ.powersetCard k : Finset (Finset (Fin c))).Nonempty :=
      powersetCard_nonempty.2 (by simpa using hkc)
    let Ψ : Fin c → (Fin c → ℝ) → ℝ := fun y t => max 0 ((1 / (k : ℝ)) *
      (univ.powersetCard k).sup' hS (fun A => ∑ j ∈ A, ((if y = j then 0 else 1) + t j - t y)))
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
          (Real.sqrt c / Real.sqrt k + 1)}).toReal := by
  intro hS Ψ H hb hm hΦ hghost hrad δ hδ hδ1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 1 ≤ c by omega)
  have hlip : ∀ y u v, |Ψ y u - Ψ y v| ≤
      (1 / Real.sqrt k) * Real.sqrt (∑ j, (u j - v j) ^ 2) + 1 * |u y - v y| := by
    intro y u v
    have := (FoundationsML.MultiClass.top_k_hinge_loss_lipschitz c k hk hkc y).1 u v
    simpa [Ψ] using this
  have hC3 := FoundationsML.MultiClass.lp_norm_mcsvm_data_dependent_bound_measurable hn hc D 2 Λ
    le_rfl hΛ Ψ (1 / Real.sqrt k) 1 (by positivity) zero_le_one hlip BΨ hBΨ
    hb hm hΦ hghost hrad δ hδ hδ1
  refine hC3.trans (le_of_eq ?_)
  congr 2; ext S; simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun h hh => ?_
  have e1 : (c : ℝ) ^ (1 - 1 / (2 : ℝ)) = Real.sqrt c := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have e2 : (c : ℝ) ^ (1 / 2 - 1 / (2 : ℝ)) = 1 := by norm_num
  rw [e1, e2, mul_one, show 1 / Real.sqrt k * Real.sqrt c = Real.sqrt c / Real.sqrt k by ring]
