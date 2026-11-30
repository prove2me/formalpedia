-- Prove2me | solution 1 for ColorfulSteinitz.barany_theorem_1_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:48:19.777757+00:00
-- url     : https://prove2.me/submissions/cc676f4b-9add-4350-a742-13b1d44b69d1

import Theorems.hex_ed.hex_a5.Thm_ColorfulSteinitz_barany_theorem_2_2
import Theorems.hex_a5.hex_12.Thm_ColorfulSteinitz_barany_lemma_2_1_ordering
import Theorems.hex_b1.hex_48.Thm_ColorfulSteinitz_barany_grinberg_signs
import Theorems.hex_f8.hex_28.Thm_IPProximity_Eisenbrand_steinitz

open Finset

theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (d : ℕ) (hd : Module.finrank ℝ E = d) (hd1 : 1 ≤ d) (k n : ℕ)
    (a : Fin k → Fin n → E) (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ j i, ‖a j i‖ ≤ L)
    (hsum : ∑ j, ∑ i, a j i = 0) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤
        min ((d : ℝ) * k) (4 * d - 2) * L := by
  classical
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  rcases le_total ((d : ℝ) * k) (4 * d - 2) with hmin | hmin
  · -- Steinitz route: one common permutation of all rows
    rw [min_eq_left hmin]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      exact ⟨fun j => j.elim0, fun m _ => by simp⟩
    rcases eq_or_lt_of_le hL0 with hL00 | hLpos
    · refine ⟨fun _ => 1, fun m _ => ?_⟩
      have hz : ∀ j i, a j i = 0 := fun j i => norm_le_zero_iff.mp (hL00 ▸ hL j i)
      simp [hz, ← hL00]
    set c : ℝ := (k : ℝ) * L with hc
    have hcpos : 0 < c := by positivity
    set x : Fin n → E := fun i => c⁻¹ • ∑ j, a j i with hx
    have hxsum : ∑ i, x i = 0 := by
      simp only [hx, ← smul_sum]
      rw [Finset.sum_comm, hsum, smul_zero]
    have hxn : ∀ i, ‖x i‖ ≤ 1 := by
      intro i
      simp only [hx, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hcpos]
      rw [inv_mul_le_iff₀ hcpos, mul_one]
      calc ‖∑ j, a j i‖ ≤ ∑ j, ‖a j i‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin k, L := sum_le_sum (fun j _ => hL j i)
        _ = c := by simp [hc]
    obtain ⟨σ, hσ⟩ := IPProximity.Eisenbrand.steinitz hd x hxsum hxn
    refine ⟨fun _ => σ, fun m hm => ?_⟩
    have hrw : ∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (σ i) =
        c • ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), x (σ i) := by
      rw [Finset.sum_comm, smul_sum]
      refine sum_congr rfl (fun i _ => ?_)
      simp only [hx, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul]
    rw [hrw, norm_smul, Real.norm_eq_abs, abs_of_pos hcpos]
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · subst hm0; simp; positivity
    · have := hσ m hm0 hm
      calc c * ‖∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), x (σ i)‖
          ≤ c * d := mul_le_mul_of_nonneg_left this hcpos.le
        _ = (d : ℝ) * k * L := by rw [hc]; ring
  · -- Bárány route: U ≤ 2V with V = (2d-1)L
    rw [min_eq_right hmin]
    have hseq := fun (N : ℕ) (w : Fin N → E) (hw : ∀ i, ‖w i‖ ≤ L) =>
      ColorfulSteinitz.barany_grinberg_signs d hd hd1 L hL0 N w hw
    obtain ⟨π, hπ⟩ := ColorfulSteinitz.barany_theorem_2_2 k n a L ((2 * d - 1 : ℝ) * L) hL hsum
      (fun p b hb => ColorfulSteinitz.barany_lemma_2_1_ordering L _ hseq k p b hb)
    refine ⟨π, fun m hm => (hπ m hm).trans (le_of_eq (by ring))⟩
