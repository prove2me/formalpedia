-- Prove2me | solution 1 for QMAQCMASpecForr.claim_10_5
-- status  : ACCEPTED   (disprove)
-- author  : @wurtle
-- created : 2026-12-17T22:17:10.123478+00:00
-- url     : https://prove2.me/submissions/92cf12f1-2d12-44b3-9851-62a5284f281d

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Claim105Disproof

/-- The other point of `{0,1}^1`. -/
def one1 : Cube 1 := fun _ => true

lemma cube1_cases (x : Cube 1) : x = zeroC 1 ∨ x = one1 := by
  cases hx : x 0
  · left
    funext i
    fin_cases i
    simp [zeroC, hx]
  · right
    funext i
    fin_cases i
    simp [one1, hx]

lemma zero_ne_one1 : zeroC 1 ≠ one1 := by
  intro h
  have := congrFun h 0
  simp [zeroC, one1] at this

lemma univ_cube1 : (Finset.univ : Finset (Cube 1)) = {zeroC 1, one1} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact cube1_cases x

lemma sum_cube1 (f : Cube 1 → ℕ) : ∑ x, f x = f (zeroC 1) + f one1 := by
  rw [univ_cube1, Finset.sum_pair zero_ne_one1]

/-- One boson in the condensate mode. -/
def condF : Fock 1 1 :=
  ⟨fun x => if x = zeroC 1 then 1 else 0, by
    show ∑ x, ((if x = zeroC 1 then (1 : Fin 2) else 0 : Fin 2) : ℕ) = 1
    rw [sum_cube1 (fun x => ((if x = zeroC 1 then (1 : Fin 2) else 0 : Fin 2) : ℕ))]
    simp [zero_ne_one1.symm]⟩

lemma occ_cond_zero : occ condF (zeroC 1) = 1 := by
  simp [occ, condF]

lemma numOdd_cond : numOdd condF = 0 := by
  unfold numOdd
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have h1 : x ≠ zeroC 1 := hx.1
  have h2 := hx.2
  simp [occ, condF, h1] at h2

lemma qec_cond : IsQEC (n := 1) (ℓ := 1) ((0 : ℕ) : ℝ) (1 / 8) condF := by
  constructor
  · rw [occ_cond_zero]
    norm_num
  · rw [numOdd_cond]
    norm_num

end Claim105Disproof

open Claim105Disproof

/-- **Claim 10.5 is false as stated** (for a real parameter `0 < o < 2^{-(n+1)}`). -/
theorem solution : ¬ (∀ (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r : ℕ) (o : ℝ) (u : Fock n ℓ)
    (hu : IsQEC r o u) (d : ℕ),
    ((Finset.univ.filter fun w : Fock n ℓ => IsQEC r o w ∧ l1dist u w = 2 * d).card : ℝ) ≤
      ((2 : ℝ) ^ (n + 1)) ^ ((d : ℝ) / 2 + o) * ((r : ℝ) + (d : ℝ) / 2 + o) ^ ((d : ℝ) / 2 + o)) := by
  intro h
  have key := h 1 1 le_rfl le_rfl 0 (1 / 8) condF qec_cond 0
  -- the count is at least one: `w = u`
  have hmem : condF ∈ (Finset.univ.filter fun w : Fock 1 1 =>
      IsQEC ((0 : ℕ) : ℝ) (1 / 8) w ∧ l1dist condF w = 2 * 0) := by
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, qec_cond, ?_⟩
    simp [l1dist]
  have hcard : (1 : ℝ) ≤ ((Finset.univ.filter fun w : Fock 1 1 =>
      IsQEC ((0 : ℕ) : ℝ) (1 / 8) w ∧ l1dist condF w = 2 * 0).card : ℝ) := by
    have := Finset.card_pos.mpr ⟨condF, hmem⟩
    exact_mod_cast this
  -- the bound is `4^{1/8} (1/8)^{1/8} = (1/2)^{1/8} < 1`
  have hbound : ((2 : ℝ) ^ (1 + 1)) ^ (((0 : ℕ) : ℝ) / 2 + 1 / 8) *
      (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) / 2 + 1 / 8) ^ (((0 : ℕ) : ℝ) / 2 + 1 / 8) < 1 := by
    have e1 : (((0 : ℕ) : ℝ) / 2 + 1 / 8) = (1 / 8 : ℝ) := by norm_num
    have e2 : (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) / 2 + 1 / 8) = (1 / 8 : ℝ) := by norm_num
    rw [e1, e2, ← Real.mul_rpow (by positivity) (by norm_num)]
    have e3 : (2 : ℝ) ^ (1 + 1) * (1 / 8) = 1 / 2 := by norm_num
    rw [e3]
    exact Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  linarith
