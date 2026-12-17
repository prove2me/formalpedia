-- Prove2me | solution 1 for Sublemma.MO.mo_266525
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:42:24.306872+00:00
-- url     : https://prove2.me/submissions/286e5590-88aa-4427-9e5d-9b05d76e00ef

import Mathlib
import Definitions.hex_bc.hex_4c.Def_Sublemma_Rem_mo_266525

set_option autoImplicit false

open Problem

open Problem

namespace OMA.P266525

lemma rec (n : ℕ) (hn : 1 ≤ n) :
    4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : Real.Gamma ((n : ℝ) + 1) = n * Real.Gamma n := Real.Gamma_add_one hn'.ne'
  have h2 : Real.Gamma ((n : ℝ) + 1 / 2 + 1) = ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) + 1 / 2) :=
    Real.Gamma_add_one (by positivity)
  have hg : 0 < Real.Gamma ((n : ℝ) + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  unfold a
  push_cast
  have e1 : ((n : ℝ) + 1 + 1 / 2) = (n : ℝ) + 1 / 2 + 1 := by ring
  rw [e1, h1, h2]
  have hp : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
  field_simp
  ring

lemma sum_eq (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, a i = 4 * (n : ℝ) ^ 2 * a n - 8 / Real.pi := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hG : Real.Gamma ((1 : ℝ) + 1 / 2) = Real.sqrt Real.pi / 2 := by
      have := Real.Gamma_add_one (s := (1 : ℝ) / 2) (by norm_num)
      rw [show (1 : ℝ) / 2 + 1 = 1 + 1 / 2 by ring] at this
      rw [this, Real.Gamma_one_half_eq]; ring
    have hpi : 0 < Real.pi := Real.pi_pos
    have hs : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    have hs0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
    simp only [Finset.Icc_self, Finset.sum_singleton]
    unfold a
    push_cast
    rw [hG, Real.Gamma_one]
    field_simp
    rw [hs]
    ring
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have := rec n hn
    push_cast
    linarith

end OMA.P266525

theorem solution :
    (∀ n : ℕ, 1 ≤ n → 4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1)) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∑ i ∈ Finset.Icc 1 n, a i = 4 * (n : ℝ) ^ 2 * a n - 8 / Real.pi) :=
  ⟨fun n hn => OMA.P266525.rec n hn, fun n hn => OMA.P266525.sum_eq n hn⟩
