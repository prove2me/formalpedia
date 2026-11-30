-- Prove2me | solution 1 for FoundationsML.MultiClass.linear_class_empirical_rademacher_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T17:44:01.06747+00:00
-- url     : https://prove2.me/submissions/8fc76cd7-8395-472a-9275-a49f96d86a3a

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

namespace K1b

lemma sg_sq {m : ℕ} (σ : Fin m → Bool) (i : Fin m) :
    (if σ i then (1 : ℝ) else -1) * (if σ i then (1 : ℝ) else -1) = 1 := by
  split_ifs <;> norm_num

lemma sum_sg_mul {m : ℕ} (i j : Fin m) :
    ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)
      = if i = j then (2 : ℝ) ^ m else 0 := by
  split_ifs with h
  · subst h
    simp only [sg_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  · set f : (Fin m → Bool) → (Fin m → Bool) := fun σ => Function.update σ i (!(σ i)) with hfdef
    have hf : Function.Involutive f := by
      intro σ; funext k
      by_cases hk : k = i
      · subst hk; simp [hfdef]
      · simp [hfdef, Function.update_of_ne hk]
    have key : ∑ σ : Fin m → Bool,
        (if f σ i then (1 : ℝ) else -1) * (if f σ j then (1 : ℝ) else -1)
        = ∑ σ : Fin m → Bool, (if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1) :=
      Fintype.sum_bijective f hf.bijective _ _ (fun _ => rfl)
    have hneg : ∀ σ : Fin m → Bool,
        (if f σ i then (1 : ℝ) else -1) * (if f σ j then (1 : ℝ) else -1)
          = -((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) := by
      intro σ
      have h1 : f σ i = !(σ i) := by simp [hfdef]
      have h2 : f σ j = σ j := by simp [hfdef, Function.update_of_ne (Ne.symm h)]
      rw [h1, h2]
      cases σ i <;> cases σ j <;> norm_num
    rw [Finset.sum_congr rfl (fun σ _ => hneg σ), Finset.sum_neg_distrib] at key
    linarith

variable {Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]

lemma norm_sq_sum {m : ℕ} (σ : Fin m → Bool) (v : Fin m → Hb) :
    ‖∑ i, (if σ i then (1 : ℝ) else -1) • v i‖ ^ 2
      = ∑ i, ∑ j, ((if σ i then (1 : ℝ) else -1) * (if σ j then (1 : ℝ) else -1)) *
          (inner (𝕜 := ℝ) (v i) (v j) : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; ring

lemma sum_norm_sq {m : ℕ} (v : Fin m → Hb) :
    ∑ σ : Fin m → Bool, ‖∑ i, (if σ i then (1 : ℝ) else -1) • v i‖ ^ 2
      = (2 : ℝ) ^ m * ∑ i, ‖v i‖ ^ 2 := by
  simp_rw [norm_sq_sum]
  rw [Finset.sum_comm]
  have : ∀ i : Fin m, ∑ σ : Fin m → Bool, ∑ j, ((if σ i then (1 : ℝ) else -1) *
      (if σ j then (1 : ℝ) else -1)) * (inner (𝕜 := ℝ) (v i) (v j) : ℝ)
      = (2 : ℝ) ^ m * ‖v i‖ ^ 2 := by
    intro i
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_sg_mul]
    simp [real_inner_self_eq_norm_sq]
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.mul_sum]

end K1b

open K1b in
theorem solution {X Hb : Type*} [NormedAddCommGroup Hb]
    [InnerProductSpace ℝ Hb] (Φ : X → Hb) (m : ℕ) (hm : 0 < m) (S : Fin m → X)
    (r Λ : ℝ) (hr : 0 ≤ r) (hΛ : 0 ≤ Λ) (hS : ∀ i, ‖Φ (S i)‖ ≤ r) :
    EmpiricalRademacherComplexity
        {g : X → ℝ | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)} S ≤
      Real.sqrt (r ^ 2 * Λ ^ 2 / m) := by
  set v : Fin m → Hb := fun i => Φ (S i) with hv
  set V : (Fin m → Bool) → Hb := fun σ => ∑ i, (if σ i then (1 : ℝ) else -1) • v i with hV
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  -- per-σ bound
  have hper : ∀ σ : Fin m → Bool,
      sSup ((fun g : X → ℝ => (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
        {g : X → ℝ | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)})
        ≤ Λ / m * ‖V σ‖ := by
    intro σ
    apply csSup_le
    · exact ⟨_, ⟨fun x => (inner (𝕜 := ℝ) (0 : Hb) (Φ x) : ℝ), ⟨0, by simp [hΛ], rfl⟩, rfl⟩⟩
    · rintro _ ⟨g, ⟨w, hw, rfl⟩, rfl⟩
      have h1 : ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * (inner (𝕜 := ℝ) w (Φ (S i)) : ℝ)
          = inner (𝕜 := ℝ) w (V σ) := by
        rw [hV, inner_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [real_inner_smul_right]
      simp only
      rw [h1]
      have h2 : (inner (𝕜 := ℝ) w (V σ) : ℝ) ≤ Λ * ‖V σ‖ :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
      calc 1 / (m : ℝ) * (inner (𝕜 := ℝ) w (V σ) : ℝ) ≤ 1 / m * (Λ * ‖V σ‖) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Λ / m * ‖V σ‖ := by ring
  -- sum of norms bound
  have hsq : ∑ i, ‖v i‖ ^ 2 ≤ m * r ^ 2 := by
    calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin m, r ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hS i) 2
      _ = m * r ^ 2 := by simp
  have hcard : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = (2 : ℝ) ^ m := by
    simp [Finset.card_univ, Fintype.card_fun]
  have hsumV : ∑ σ : Fin m → Bool, ‖V σ‖ ≤ (2 : ℝ) ^ m * Real.sqrt (m * r ^ 2) := by
    have hCS := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → Bool)))
      (f := fun σ => ‖V σ‖)
    rw [hcard, hV, sum_norm_sq] at hCS
    have hb : (∑ σ : Fin m → Bool, ‖V σ‖) ^ 2 ≤ ((2 : ℝ) ^ m) ^ 2 * (m * r ^ 2) := by
      calc (∑ σ : Fin m → Bool, ‖V σ‖) ^ 2 ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * ∑ i, ‖v i‖ ^ 2) := hCS
        _ ≤ (2 : ℝ) ^ m * ((2 : ℝ) ^ m * (m * r ^ 2)) := by gcongr
        _ = ((2 : ℝ) ^ m) ^ 2 * (m * r ^ 2) := by ring
    have := Real.abs_le_sqrt hb
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
    exact (le_abs_self _).trans this
  -- combine
  unfold EmpiricalRademacherComplexity
  calc (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool,
        sSup ((fun g : X → ℝ => (1 / (m : ℝ)) *
          ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) ''
          {g : X → ℝ | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)})
      ≤ (1 / (2 : ℝ) ^ m) * ∑ σ : Fin m → Bool, Λ / m * ‖V σ‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hper σ) (by positivity)
    _ = (1 / (2 : ℝ) ^ m) * (Λ / m) * ∑ σ : Fin m → Bool, ‖V σ‖ := by
        rw [← Finset.mul_sum]; ring
    _ ≤ (1 / (2 : ℝ) ^ m) * (Λ / m) * ((2 : ℝ) ^ m * Real.sqrt (m * r ^ 2)) :=
        mul_le_mul_of_nonneg_left hsumV (by positivity)
    _ = Λ / m * Real.sqrt (m * r ^ 2) := by field_simp
    _ = Real.sqrt (r ^ 2 * Λ ^ 2 / m) := by
        rw [← Real.sqrt_sq (show 0 ≤ Λ / m by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1
        field_simp
