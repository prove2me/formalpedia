-- Prove2me | solution 1 for MixedPB.seq_phragmen_adapted_time_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:47:01.366811+00:00
-- url     : https://prove2.me/submissions/03046384-9492-4505-850d-0747fa33fd7d

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (ℓ : Fin n → ℝ) (p : P) :
    ∃! t : ℝ, ∑ i ∈ supporters I p, max 0 (t - ℓ i) = I.cost p := by
  set f : ℝ → ℝ := fun t => ∑ i ∈ supporters I p, max 0 (t - ℓ i) with hf
  have hne : (supporters I p).Nonempty := by
    simpa [supporters] using I.support_nonempty p
  have hc := I.cost_pos p
  have hcont : Continuous f := by
    simp only [hf]
    fun_prop
  obtain ⟨j, hj, hjmin⟩ := (supporters I p).exists_min_image ℓ hne
  have h0 : f (ℓ j) = 0 := by
    simp only [hf]
    apply Finset.sum_eq_zero
    intro i hi
    have := hjmin i hi
    exact max_eq_left (by linarith)
  have h1 : I.cost p ≤ f (ℓ j + I.cost p) := by
    simp only [hf]
    calc I.cost p = max 0 (ℓ j + I.cost p - ℓ j) := by
            rw [max_eq_right (by linarith)]; ring
      _ ≤ ∑ i ∈ supporters I p, max 0 (ℓ j + I.cost p - ℓ i) :=
          Finset.single_le_sum (f := fun i => max 0 (ℓ j + I.cost p - ℓ i))
            (fun i _ => le_max_left _ _) hj
  have hle : ℓ j ≤ ℓ j + I.cost p := by linarith
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hle hcont.continuousOn
    (show I.cost p ∈ Set.Icc (f (ℓ j)) (f (ℓ j + I.cost p)) from ⟨by rw [h0]; exact hc.le, h1⟩)
  refine ⟨t, ht, ?_⟩
  -- strict monotonicity where f is positive
  have hmono : ∀ a b, a < b → 0 < f a → f a < f b := by
    intro a b hab hpos
    simp only [hf] at hpos ⊢
    obtain ⟨k, hk, hkpos⟩ : ∃ k ∈ supporters I p, 0 < max 0 (a - ℓ k) := by
      by_contra hcon
      push Not at hcon
      have : ∑ i ∈ supporters I p, max 0 (a - ℓ i) ≤ 0 :=
        Finset.sum_nonpos hcon
      linarith
    apply Finset.sum_lt_sum
    · intro i _
      exact max_le_max le_rfl (by linarith)
    · refine ⟨k, hk, ?_⟩
      have : 0 < a - ℓ k := by
        rcases le_or_gt (a - ℓ k) 0 with h | h
        · rw [max_eq_left h] at hkpos; exact absurd hkpos (lt_irrefl 0)
        · exact h
      rw [max_eq_right this.le, max_eq_right (by linarith)]
      linarith
  intro s hs
  change f s = I.cost p at hs
  change f t = I.cost p at ht
  rcases lt_trichotomy s t with h | h | h
  · have := hmono s t h (by rw [hs]; exact hc); linarith
  · exact h
  · have := hmono t s h (by rw [ht]; exact hc); linarith
