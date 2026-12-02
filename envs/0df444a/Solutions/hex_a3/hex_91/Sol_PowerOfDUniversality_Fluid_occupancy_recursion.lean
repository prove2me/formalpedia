-- Prove2me | solution 1 for PowerOfDUniversality.Fluid.occupancy_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:12:45.46317+00:00
-- url     : https://prove2.me/submissions/02838033-cca9-4813-8276-3ecf410ea74c

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid.RecAux

open PowerOfDUniversality.Fluid

/-- If the ordered level `level N Q c` is positive, that level is occupied. -/
lemma one_le_of_level_pos {N : ℕ} {Q : ℕ →₀ ℕ} {c : ℕ} (h : 1 ≤ level N Q c) :
    1 ≤ Q (level N Q c) := by
  classical
  unfold level at h ⊢
  set s := Q.support.filter (fun i => N + 1 ≤ Q i + c)
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs] at h; simp at h
  · obtain ⟨i, hi, hmax⟩ := s.exists_max_image id hs
    have hsup : s.sup id = i := by
      apply le_antisymm
      · exact Finset.sup_le (fun j hj => hmax j hj)
      · exact Finset.le_sup (f := id) hi
    rw [hsup]
    have := (Finset.mem_filter.mp hi).1
    rw [Finsupp.mem_support_iff] at this
    omega

/-- Counting arrivals to level `i` among the first `n` events. -/
noncomputable def acnt (N : ℕ) (b : ℕ∞) (lam : ℝ) (pol : Scheme) (Q₀ : ℕ →₀ ℕ)
    (ξ : ℕ → ℕ → ℝ) (n i : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun k =>
    IsArrival N lam (ξ (k + 1)) ∧
      level N (eventState N b lam pol Q₀ ξ k).Q
        (pol (k + 1) (eventState N b lam pol Q₀ ξ k).Q (ξ (k + 1))) + 1 = i)).card

/-- Counting departures from level `i` among the first `n` events. -/
noncomputable def dcnt (N : ℕ) (b : ℕ∞) (lam : ℝ) (pol : Scheme) (Q₀ : ℕ →₀ ℕ)
    (ξ : ℕ → ℕ → ℝ) (n i : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter (fun k =>
    ¬ IsArrival N lam (ξ (k + 1)) ∧
      level N (eventState N b lam pol Q₀ ξ k).Q (uniformPos N (ξ (k + 1) 2)) = i)).card

lemma event_recursion (N : ℕ) (b : ℕ∞) (lam : ℝ) (pol : Scheme) (Q₀ : ℕ →₀ ℕ)
    (ξ : ℕ → ℕ → ℝ) (i : ℕ) (hi1 : 1 ≤ i) (hib : (i : ℕ∞) ≤ b) (n : ℕ) :
    (eventState N b lam pol Q₀ ξ n).Q i + dcnt N b lam pol Q₀ ξ n i =
      Q₀ i + acnt N b lam pol Q₀ ξ n i := by
  classical
  induction n with
  | zero => simp [eventState, acnt, dcnt]
  | succ n ih =>
    set x := eventState N b lam pol Q₀ ξ n with hx
    have hA : acnt N b lam pol Q₀ ξ (n + 1) i = acnt N b lam pol Q₀ ξ n i +
        (if IsArrival N lam (ξ (n + 1)) ∧
          level N x.Q (pol (n + 1) x.Q (ξ (n + 1))) + 1 = i then 1 else 0) := by
      unfold acnt
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hD : dcnt N b lam pol Q₀ ξ (n + 1) i = dcnt N b lam pol Q₀ ξ n i +
        (if ¬ IsArrival N lam (ξ (n + 1)) ∧
          level N x.Q (uniformPos N (ξ (n + 1) 2)) = i then 1 else 0) := by
      unfold dcnt
      rw [Finset.range_add_one, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hstep : eventState N b lam pol Q₀ ξ (n + 1) = step N b lam pol (n + 1) (ξ (n + 1)) x := rfl
    rw [hA, hD, hstep]
    unfold step
    by_cases harr : IsArrival N lam (ξ (n + 1))
    · simp only [harr, if_true, not_true_eq_false, false_and, if_false, add_zero, true_and]
      set c := pol (n + 1) x.Q (ξ (n + 1))
      unfold addItem
      split_ifs with hlt hli hli
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, hli, if_true]
        omega
      · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, if_neg hli]
        omega
      · exfalso
        apply hlt
        rw [← hli] at hib
        exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self _) hib
      · simp only [add_zero]; exact ih
    · simp only [harr, if_false, not_false_eq_true, true_and, false_and, add_zero]
      set k := uniformPos N (ξ (n + 1) 2)
      unfold removeItem
      split_ifs with h1 hli hli
      · have hpos := one_le_of_level_pos h1
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, hli, if_true]
        rw [hli] at hpos
        omega
      · simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply, if_neg hli]
        omega
      · omega
      · simpa using ih

end PowerOfDUniversality.Fluid.RecAux

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.RecAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ} {b : ℕ∞} {lam : ℝ}
    (sys : System P N b lam) (pol : Scheme) (ω : Ω) (t : ℝ) (i : ℕ) (hi1 : 1 ≤ i)
    (hib : (i : ℕ∞) ≤ b) :
    sys.occ pol ω t i + sys.departuresFrom pol ω t i = sys.Q0 ω i + sys.arrivalsTo pol ω t i :=
  event_recursion N b lam pol (sys.Q0 ω) (sys.marks ω) i hi1 hib (sys.count ω t)
