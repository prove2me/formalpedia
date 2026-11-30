-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_vote_margin_basic_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T09:51:24.830978+00:00
-- url     : https://prove2.me/submissions/a2ad2ef7-aad7-493b-93cb-213e9c6f4617

import Mathlib

theorem solution {Y : Type*} [Fintype Y] [DecidableEq Y] [Nontrivial Y] (ℓ : ℕ) (hℓ : 0 < ℓ)
    (M : Y → Fin ℓ → ℝ) (f : Fin ℓ → ℝ) (η : ℝ) (hη : 0 < η) :
    (∀ r r' : Y,
      ∑ s, Real.exp (-(η * (M r s * f s))) ≤ ∑ s, Real.exp (-(η * (M r' s * f s))) ↔
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r' s * f s)))) ≤
        -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s))))) ∧
    ((∀ r s, |M r s| ≤ 1) → (∀ s, |f s| ≤ 1) → ∀ r : Y,
      -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M r s * f s)))) ∈
        Set.Icc (-1 : ℝ) 1) ∧
    (∀ y : Y, 0 < (1 / 2) *
        (-(1 / η) * Real.log ((1 / (ℓ : ℝ)) * ∑ s, Real.exp (-(η * (M y s * f s)))) -
          (Finset.univ.erase y).sup' Finset.univ_nontrivial.erase_nonempty
            (fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) *
              ∑ s, Real.exp (-(η * (M r s * f s)))))) ↔
      ∀ r ≠ y, ∑ s, Real.exp (-(η * (M y s * f s))) < ∑ s, Real.exp (-(η * (M r s * f s)))) := by
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hne : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  set d : Y → ℝ := fun r => ∑ s, Real.exp (-(η * (M r s * f s))) with hd
  have hdpos : ∀ r, 0 < d r := fun r => Finset.sum_pos (fun s _ => Real.exp_pos _) hne
  set ν : Y → ℝ := fun r => -(1 / η) * Real.log ((1 / (ℓ : ℝ)) * d r) with hν
  -- strict antitonicity
  have key : ∀ r r', d r < d r' ↔ ν r' < ν r := by
    intro r r'
    have h1 : 0 < (1 / (ℓ : ℝ)) * d r := mul_pos (by positivity) (hdpos r)
    have h2 : 0 < (1 / (ℓ : ℝ)) * d r' := mul_pos (by positivity) (hdpos r')
    have hinv : (0 : ℝ) < 1 / η := by positivity
    simp only [hν]
    constructor
    · intro h
      have := Real.log_lt_log h1 (mul_lt_mul_of_pos_left h (by positivity))
      nlinarith
    · intro h
      by_contra hc
      push Not at hc
      have := Real.log_le_log h2 (mul_le_mul_of_nonneg_left hc (by positivity))
      nlinarith
  have keyle : ∀ r r', d r ≤ d r' ↔ ν r' ≤ ν r := by
    intro r r'
    rw [← not_lt, ← not_lt, key]
  refine ⟨fun r r' => keyle r r', ?_, ?_⟩
  · intro hM hf r
    have hb : ∀ s, |M r s * f s| ≤ 1 := by
      intro s; rw [abs_mul]
      calc |M r s| * |f s| ≤ 1 * 1 := mul_le_mul (hM r s) (hf s) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hcard : ∑ _s : Fin ℓ, (1 : ℝ) = ℓ := by simp
    have hlo : Real.exp (-η) ≤ (1 / (ℓ : ℝ)) * d r := by
      have : (ℓ : ℝ) * Real.exp (-η) ≤ d r := by
        rw [← hcard, Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [one_mul]; apply Real.exp_le_exp.2
        have := (abs_le.1 (hb s)).2; nlinarith
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hℓR]; linarith
    have hhi : (1 / (ℓ : ℝ)) * d r ≤ Real.exp η := by
      have : d r ≤ (ℓ : ℝ) * Real.exp η := by
        rw [← hcard, Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        rw [one_mul]; apply Real.exp_le_exp.2
        have := (abs_le.1 (hb s)).1; nlinarith
      rw [one_div, inv_mul_eq_div, div_le_iff₀ hℓR]; linarith
    have hpos : 0 < (1 / (ℓ : ℝ)) * d r := mul_pos (by positivity) (hdpos r)
    have l1 := Real.log_le_log (Real.exp_pos _) hlo
    have l2 := Real.log_le_log hpos hhi
    rw [Real.log_exp] at l1 l2
    change ν r ∈ Set.Icc (-1 : ℝ) 1
    simp only [hν, Set.mem_Icc]
    constructor
    · have : (1 / η) * Real.log ((1 / (ℓ : ℝ)) * d r) ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one hη]; exact l2
      linarith
    · have : -1 ≤ (1 / η) * Real.log ((1 / (ℓ : ℝ)) * d r) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hη]; linarith
      linarith
  · intro y
    have hne' := Finset.univ_nontrivial.erase_nonempty (a := y) (s := (Finset.univ : Finset Y))
    change 0 < (1 / 2) * (ν y - (Finset.univ.erase y).sup' hne' ν) ↔ ∀ r ≠ y, d y < d r
    constructor
    · intro h r hr
      have h2 := Finset.le_sup' ν (Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩)
      rw [key]; linarith
    · intro h
      obtain ⟨r, hr, hrM⟩ := Finset.exists_mem_eq_sup' hne' ν
      rw [hrM]
      have := (key y r).1 (h r (Finset.ne_of_mem_erase hr))
      linarith
