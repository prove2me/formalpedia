-- Prove2me | solution 1 for FoundationsML.MultiClass.mcsvm_gaussian_complexity_bounds_corollaries_11_15
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:36:55.395671+00:00
-- url     : https://prove2.me/submissions/ded2117a-3dd3-4a6a-8aaf-2c00ec01dfab

import Mathlib
import Theorems.hex_68.hex_2a.Thm_FoundationsML_MultiClass_lp_norm_mcsvm_gaussian_complexity_bound
import Theorems.hex_1b.hex_82.Thm_FoundationsML_MultiClass_multiclass_loss_lipschitz_constants_examples

open MeasureTheory ProbabilityTheory Finset

theorem solution {T : Type} [Fintype T] [Nonempty T] {n c d : ℕ} (hc : 2 ≤ c)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → Fin c)
    (W : T → Fin c → EuclideanSpace ℝ (Fin d)) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hW : ∀ t, (∑ j, ‖W t j‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Λ)
    (ℓ : ℝ → ℝ) (Lℓ : ℝ) (hLℓ : 0 ≤ Lℓ) (hanti : Antitone ℓ)
    (hlip : ∀ a b, |ℓ a - ℓ b| ≤ Lℓ * |a - b|) (hne : ∀ i, (univ.erase (y i)).Nonempty) :
    let G : (Fin n → (Fin c → ℝ) → ℝ) → ℝ := fun f =>
      ∫ ω, univ.sup' univ_nonempty
        (fun t => ∑ i, ω (Sum.inl i) * f i (fun j => inner ℝ (W t j) (x i)))
        ∂(Measure.pi fun _ : Fin n ⊕ (Fin n × Fin c) => gaussianReal 0 1)
    let A : ℝ := ∑ i, ‖x i‖ ^ 2
    -- Corollary 11: Crammer–Singer
    G (fun i t => (univ.erase (y i)).sup' (hne i) (fun j => ℓ (t (y i) - t j))) ≤
        Real.sqrt 2 * Λ * (2 * Lℓ * Real.sqrt c) * Real.sqrt A ∧
    -- Corollary 12: multinomial logistic regression
    G (fun i t => Real.log (∑ j, Real.exp (t j - t (y i)))) ≤
        Real.sqrt 2 * Λ * (2 * Real.sqrt c) * Real.sqrt A ∧
    -- Corollary 13: Weston–Watkins
    G (fun i t => ∑ j, ℓ (t (y i) - t j)) ≤ Real.sqrt 2 * Λ * (2 * Lℓ * c) * Real.sqrt A ∧
    -- Corollary 14: Lee–Lin–Wahba
    G (fun i t => ∑ j ∈ univ.erase (y i), ℓ (-t j)) ≤ Real.sqrt 2 * Λ * (Lℓ * c) * Real.sqrt A ∧
    -- Corollary 15: Jenssen et al.
    G (fun i t => ℓ (t (y i))) ≤ Real.sqrt 2 * Λ * Lℓ * Real.sqrt A := by
  intro G A
  have hc1 : 1 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
  have hr1 : (c : ℝ) ^ (1 - 1 / (2 : ℝ)) = Real.sqrt c := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have hr2 : (c : ℝ) ^ (1 / 2 - 1 / (2 : ℝ)) = 1 := by norm_num
  have key := fun (f : Fin n → (Fin c → ℝ) → ℝ) (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
      (hf : ∀ i u v, |f i u - f i v| ≤ L1 * Real.sqrt (∑ j, (u j - v j) ^ 2) + L2 * |u (y i) - v (y i)|) =>
    FoundationsML.MultiClass.lp_norm_mcsvm_gaussian_complexity_bound hc1 x y f L1 L2 hL1 hL2 hf W 2 Λ
      le_rfl hΛ hW
  have E := fun i => FoundationsML.MultiClass.multiclass_loss_lipschitz_constants_examples c hc (y i)
    ℓ Lℓ hLℓ hanti hlip (hne i)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := key (fun i t => (univ.erase (y i)).sup' (hne i) (fun j => ℓ (t (y i) - t j))) (2 * Lℓ) 0 (by positivity) le_rfl (fun i u v => by
      have := (E i).1.2.1 u v; simp only at this; linarith [abs_nonneg (u (y i) - v (y i))])
    rw [hr1, hr2] at h
    refine h.trans (le_of_eq ?_); ring
  · have h := key (fun i t => Real.log (∑ j, Real.exp (t j - t (y i)))) 2 0 (by norm_num) le_rfl (fun i u v => by
      have := (E i).2.1.2 u v; simp only at this; linarith [abs_nonneg (u (y i) - v (y i))])
    rw [hr1, hr2] at h
    refine h.trans (le_of_eq ?_); ring
  · have h := key (fun i t => ∑ j, ℓ (t (y i) - t j)) (Lℓ * Real.sqrt c) (Lℓ * c) (by positivity) (by positivity) (fun i u v => by
      have := (E i).2.2.1.1 u v; simp only at this; linarith)
    rw [hr1, hr2] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc Lℓ (Real.sqrt c) (Real.sqrt c), hsc]; ring
  · have h := key (fun i t => ∑ j ∈ univ.erase (y i), ℓ (-t j)) (Lℓ * Real.sqrt c) 0 (by positivity) le_rfl (fun i u v => by
      have := (E i).2.2.2.1.1 u v; simp only at this; linarith [abs_nonneg (u (y i) - v (y i))])
    rw [hr1, hr2] at h
    refine h.trans (le_of_eq ?_)
    rw [mul_assoc Lℓ (Real.sqrt c) (Real.sqrt c), hsc]; ring
  · have h := key (fun i t => ℓ (t (y i))) 0 Lℓ le_rfl hLℓ (fun i u v => by
      have := (E i).2.2.2.2.1 u v; simp only at this; linarith)
    rw [hr1, hr2] at h
    refine h.trans (le_of_eq ?_); ring
