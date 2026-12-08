-- Prove2me | solution 1 for Noba2018.Periodic.deterministicPolicyPrefixBound
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:40:11.021252+00:00
-- url     : https://prove2.me/submissions/b48e71aa-24f8-433a-a680-4a51eecb5b7d

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model

open MeasureTheory Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal BigOperators
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (L : SpectrallyNegativeLevy P 𝓕) (T : ℕ → Ω → ℝ≥0)
    (a : ℕ → Ω → ℝ) (ω : Ω) (x : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ L.c)
    (hpath : ∀ t : ℝ≥0, L.X t ω = L.c*(t : ℝ))
    (hmono : StrictMono (fun n => T n ω))
    (hcap : ∀ n : ℕ, a n ω ≤ max 0 (available L x T a n ω)) :
    ∀ n : ℕ, (∑ j ∈ Finset.range (n+1), a j ω) ≤ x+L.c*(T n ω : ℝ) := by
  let S := fun n : ℕ => ∑ j ∈ Finset.range n, a j ω
  have hp (n : ℕ) : paidBefore T a (T n ω) ω = S n := by
    unfold paidBefore S
    simp_rw [hmono.lt_iff_lt]
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      exact if_pos (Finset.mem_range.mp hj)
    · intro j hj
      exact if_neg fun h => hj (Finset.mem_range.mpr h)
  have hAvail (n : ℕ) : available L x T a n ω = x+L.c*(T n ω : ℝ)-S n := by
    simp [available,hpath,hp]
  intro n
  show S (n+1) ≤ x+L.c*(T n ω : ℝ)
  induction n with
  | zero =>
    have h := hcap 0
    have hs0 : S 0 = 0 := rfl
    have hh : max (0:ℝ) (x+L.c*(T 0 ω : ℝ)) = x+L.c*(T 0 ω : ℝ) :=
      max_eq_right (add_nonneg hx (mul_nonneg hc (T 0 ω).2))
    rw [hAvail 0,hs0,sub_zero,hh] at h
    simpa [S] using h
  | succ n ih =>
    have ht : x+L.c*(T n ω : ℝ) ≤ x+L.c*(T (n+1) ω : ℝ) :=
      add_le_add_right (mul_le_mul_of_nonneg_left
        (NNReal.coe_le_coe.mpr (hmono.monotone (Nat.le_succ n))) hc) _
    have ha := hcap (n+1)
    rw [hAvail (n+1), max_eq_right (sub_nonneg.mpr (ih.trans ht))] at ha
    change (∑ j ∈ Finset.range (n+1+1), a j ω) ≤ _
    rw [Finset.sum_range_succ]
    change S (n+1)+a (n+1) ω ≤ _
    linarith

#print axioms solution
