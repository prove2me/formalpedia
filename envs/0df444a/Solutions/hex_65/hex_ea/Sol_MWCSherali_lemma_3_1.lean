-- Prove2me | solution 1 for MWCSherali.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T17:50:57.680097+00:00
-- url     : https://prove2.me/submissions/2cc67b46-b843-49fe-834a-ac6d623bd67f

import Mathlib
import Definitions.hex_d8.hex_e4.Def_MWCSherali_Grid
import Definitions.hex_a6.hex_a5.Def_MWCSherali_FlowFeasible

open MWCSherali

theorem mwc31_inflow_weight (k n : ℕ) (a i : Fin k) (hia : i ≠ a) (x' : Grid k n) (c : ℝ) :
    ∑ x : Grid k n, (x.1 a : ℝ) * (if x'.1 + Pi.single i 1 = x.1 + Pi.single a 1 then c else 0) =
      ((x'.1 a : ℝ) - if 0 < x'.1 a then 1 else 0) * c := by
  by_cases h0 : x'.1 a = 0
  · rw [Finset.sum_eq_zero]
    · simp [h0]
    · intro x _
      rw [if_neg, mul_zero]
      intro h
      have := congrFun h a
      simp [hia.symm, h0] at this
  · have hpos : 0 < x'.1 a := Nat.pos_of_ne_zero h0
    set y : Fin k → ℕ := fun j => x'.1 j + (Pi.single i 1 : Fin k → ℕ) j - (Pi.single a 1 : Fin k → ℕ) j with hy
    have hya : ∀ j, y j + (Pi.single a 1 : Fin k → ℕ) j = x'.1 j + (Pi.single i 1 : Fin k → ℕ) j := by
      intro j
      simp only [hy, Pi.single_apply]
      by_cases hj : j = a
      · subst hj; simp; omega
      · simp [hj]
    have hsum : ∑ j, y j = n := by
      have h1 : ∑ j, (y j + (Pi.single a 1 : Fin k → ℕ) j) = ∑ j, (x'.1 j + (Pi.single i 1 : Fin k → ℕ) j) :=
        Finset.sum_congr rfl (fun j _ => hya j)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, x'.2] at h1
      simp at h1
      omega
    obtain ⟨y0, hy0⟩ : ∃ y0 : Grid k n, y0.1 = y := ⟨⟨y, hsum⟩, rfl⟩
    have hpt : ∀ x : Grid k n,
        (x.1 a : ℝ) * (if x'.1 + Pi.single i 1 = x.1 + Pi.single a 1 then c else 0) =
          if x = y0 then ((x'.1 a : ℝ) - 1) * c else 0 := by
      intro x
      by_cases hc : x'.1 + Pi.single i 1 = x.1 + Pi.single a 1
      · have hx : x = y0 := by
          apply Subtype.ext
          funext j
          have := congrFun hc j
          have h2 := hya j
          simp only [Pi.add_apply] at this
          rw [hy0]
          omega
        have hxa : (x.1 a : ℝ) = (x'.1 a : ℝ) - 1 := by
          have := congrFun hc a
          simp [hia.symm] at this
          have : x.1 a = x'.1 a - 1 := by omega
          rw [this, Nat.cast_sub (by omega)]; simp
        rw [if_pos hc, if_pos hx, hxa]
      · rw [if_neg hc, mul_zero, if_neg]
        rintro rfl
        apply hc
        funext j
        rw [hy0] at *
        simpa using (hya j).symm
    rw [Finset.sum_congr rfl (fun x _ => hpt x), Finset.sum_ite_eq']
    simp [hpos]

theorem mwc31_commodity (k n : ℕ) (f : Fin k → Grid k n → Fin k → ℝ)
    (b : Grid k n → Fin k → ℝ) (h : FlowFeasible k n f b) (a : Fin k) :
    ∑ x ∈ Finset.univ.filter (fun x : Grid k n => 0 < x.1 a),
        ∑ i ∈ Finset.univ.filter (· ≠ a), f a x i = (n : ℝ) := by
  obtain ⟨-, -, -, hcons⟩ := h
  set F := Finset.univ.filter (fun x : Grid k n => 0 < x.1 a) with hF
  set I := Finset.univ.filter (· ≠ a) with hI
  set ind : Grid k n → ℝ := fun x => if 0 < x.1 a then 1 else 0 with hind
  -- weight each conservation constraint by `x_a`
  have hw : ∑ x ∈ F, (x.1 a : ℝ) * (∑ i ∈ I, f a x i -
      ∑ i ∈ I, ∑ x' : Grid k n,
        (if x'.1 + Pi.single i 1 = x.1 + Pi.single a 1 then f a x' i else 0)) = n := by
    rw [Finset.sum_congr rfl (fun x hx => by
      rw [hcons x a (Finset.mem_filter.mp hx).2])]
    by_cases hn : n = 0
    · subst hn
      rw [Nat.cast_zero]
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have := (Finset.mem_filter.mp hx).2
      have hle : x.1 a ≤ 0 := by
        have h2 : ∑ j, x.1 j = 0 := x.2
        have h3 : x.1 a ≤ ∑ j, x.1 j :=
          Finset.single_le_sum (f := fun j => x.1 j) (fun j _ => Nat.zero_le _) (Finset.mem_univ a)
        omega
      omega
    have hc : corner k n a ∈ F := by
      rw [hF, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [corner]; omega⟩
    simp_rw [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' F, if_pos hc]
    simp [corner]
  -- the weight `x_a` vanishes off `F`
  have hext : ∀ g : Grid k n → ℝ, ∑ x ∈ F, (x.1 a : ℝ) * g x = ∑ x, (x.1 a : ℝ) * g x := by
    intro g
    rw [Finset.sum_filter_of_ne]
    intro x _ hx
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0] at hx
    simp at hx
  rw [hext, Finset.sum_congr rfl (fun x _ => mul_sub _ _ _), Finset.sum_sub_distrib] at hw
  have hin : ∑ x : Grid k n, (x.1 a : ℝ) * ∑ i ∈ I, ∑ x' : Grid k n,
      (if x'.1 + Pi.single i 1 = x.1 + Pi.single a 1 then f a x' i else 0) =
      ∑ x' : Grid k n, ∑ i ∈ I, ((x'.1 a : ℝ) - ind x') * f a x' i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (t := I)]
    rw [Finset.sum_comm (s := Finset.univ) (t := I)]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x' _ => ?_)
    exact mwc31_inflow_weight k n a i (Finset.mem_filter.mp hi).2 x' (f a x' i)
  rw [hin] at hw
  rw [← hw, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  split_ifs with hx
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [hind, if_pos hx]; ring
  · refine (Finset.sum_eq_zero (fun i _ => ?_)).symm
    simp only [hind, if_neg hx]; rw [Nat.eq_zero_of_not_pos hx]; ring

theorem solution (k n : ℕ) (_hn : 0 < n) (f : Fin k → MWCSherali.Grid k n → Fin k → ℝ)
    (b : MWCSherali.Grid k n → Fin k → ℝ) (h : MWCSherali.FlowFeasible k n f b) :
    ∑ a, ∑ x ∈ Finset.univ.filter (fun x : MWCSherali.Grid k n => 0 < x.1 a),
        ∑ i ∈ Finset.univ.filter (· ≠ a), f a x i = (k * n : ℝ) := by
  rw [Finset.sum_congr rfl (fun a _ => mwc31_commodity k n f b h a)]
  simp
