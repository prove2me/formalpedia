-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.kestenPathwiseNormaliser
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:38:10.319868+00:00
-- url     : https://prove2.me/submissions/5497519f-0194-44c9-9d64-4156195c8881

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega)
    (Z : Nat → Omega → Real) (hm : ∀ i, Measurable (Z i))
    (hnon : ∀ i w, 0 ≤ Z i w)
    (hdiv : ∀ᵐ w ∂P, Tendsto (fun n : Nat => (∑ i ∈ Finset.range n,Z i w)/(n:Real)) atTop atTop) :
    let S := fun (n : Nat) (w : Omega) => ∑ i ∈ Finset.range n, Z i w
    let r := fun (n : Nat) (w : Omega) => ⨅ j : Nat, S (n+j) w / ((n+j:Nat):Real)
    let a := fun (n : Nat) (w : Omega) => ((n:Real)+1)*max 1 (r n w)
    (∀ n, Measurable (a n)) ∧ (∀ n w, 0 < a n w) ∧
    (∀ w, Monotone (fun n => a n w)) ∧
    (∀ w, Monotone (fun n => a n w/((n:Real)+1))) ∧
    (∀ᵐ w ∂P, Tendsto (fun n => a n w) atTop atTop ∧
      Tendsto (fun n => a n w/((n:Real)+1)) atTop atTop ∧
      ∀ᶠ n : Nat in atTop, a n w ≤ 2*S n w) ∧
    (∀ n w x, 0 < n → a n w < x →
      ∃ k : Nat, n ≤ k ∧ S k w/(k:Real) < x/(n:Real)) := by
  classical
  let S := fun (n : Nat) (w : Omega) => ∑ i ∈ Finset.range n, Z i w
  let r := fun (n : Nat) (w : Omega) => ⨅ j : Nat, S (n+j) w / ((n+j:Nat):Real)
  let a := fun (n : Nat) (w : Omega) => ((n:Real)+1)*max 1 (r n w)
  have hS (n : Nat) : Measurable (S n) := Finset.measurable_fun_sum _ fun i _ => hm i
  have hS0 (n : Nat) (w : Omega) : 0 ≤ S n w := Finset.sum_nonneg fun i _ => hnon i w
  have hb (n : Nat) (w : Omega) :
      BddBelow (Set.range (fun j : Nat => S (n+j) w / ((n+j:Nat):Real))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact div_nonneg (hS0 _ _) (by positivity)
  have hrle (n j : Nat) (w : Omega) : r n w ≤ S (n+j) w / ((n+j:Nat):Real) :=
    ciInf_le (hb n w) j
  have hrMono (w : Omega) : Monotone (fun n => r n w) := by
    intro n m hnm
    apply le_ciInf
    intro j
    have he : n+(m-n+j)=m+j := by omega
    simpa only [he] using hrle n (m-n+j) w
  have hcancel (n : Nat) (w : Omega) : a n w/((n:Real)+1)=max 1 (r n w) := by
    dsimp [a]
    field_simp
  have haPos (n : Nat) (w : Omega) : 0 < a n w := by
    dsimp [a]
    exact mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  change (∀ n, Measurable (a n)) ∧ (∀ n w, 0 < a n w) ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_,haPos,?_,?_,?_,?_⟩
  · intro n
    have hrm : Measurable (r n) := Measurable.iInf fun j => (hS (n+j)).div_const _
    exact measurable_const.mul (measurable_const.max hrm)
  · intro w n m hnm
    dsimp [a]
    apply mul_le_mul
    · exact_mod_cast Nat.add_le_add_right hnm 1
    · exact max_le_max_left _ (hrMono w hnm)
    · exact zero_le_one.trans (le_max_left _ _)
    · positivity
  · intro w n m hnm
    change a n w/((n:Real)+1) ≤ a m w/((m:Real)+1)
    rw [hcancel,hcancel]
    exact max_le_max_left _ (hrMono w hnm)
  · filter_upwards [hdiv] with w hw
    have hrdiv : Tendsto (fun n => max 1 (r n w)) atTop atTop := by
      apply tendsto_atTop.2
      intro b
      obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hw) b)
      filter_upwards [eventually_ge_atTop N] with n hn
      apply le_trans _ (le_max_right _ _)
      apply le_ciInf
      intro j
      exact hN (n+j) (by omega)
    refine ⟨?_,?_,?_⟩
    · change Tendsto (fun n => a n w) atTop atTop
      apply tendsto_atTop_mono (fun n => ?_) hrdiv
      change max 1 (r n w) ≤ ((n:Real)+1)*max 1 (r n w)
      exact le_mul_of_one_le_left (zero_le_one.trans (le_max_left _ _)) (by linarith [Nat.cast_nonneg (α:=Real) n])
    · change Tendsto (fun n => a n w/((n:Real)+1)) atTop atTop
      simp only [hcancel]
      exact hrdiv
    · have hr1 : ∀ᶠ n in atTop, 1 ≤ r n w := by
        obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_atTop.1 hw) 1)
        filter_upwards [eventually_ge_atTop N] with n hn
        apply le_ciInf
        intro j
        exact hN (n+j) (by omega)
      filter_upwards [hr1,eventually_ge_atTop (1:Nat)] with n hn hn1
      have hnR : (1:Real) ≤ (n:Real) := by exact_mod_cast hn1
      have hn0 : (0:Real) < (n:Real) := by linarith
      have hh : r n w ≤ S n w/(n:Real) := by simpa using hrle n 0 w
      change ((n:Real)+1)*max 1 (r n w) ≤ 2*S n w
      rw [max_eq_right hn]
      apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
      rw [← mul_div_assoc,div_le_iff₀ hn0]
      nlinarith [hS0 n w]
  · intro n w x hn hx
    have hnR : (0:Real) < (n:Real) := by exact_mod_cast hn
    have ha' : r n w < x/(n:Real) := by
      apply (lt_div_iff₀ hnR).2
      have hm1 : 1 ≤ max 1 (r n w) := le_max_left _ _
      have h : r n w*(n:Real) ≤ a n w := by
        change r n w*(n:Real) ≤ ((n:Real)+1)*max 1 (r n w)
        calc
          _ ≤ max 1 (r n w)*(n:Real) := mul_le_mul_of_nonneg_right (le_max_right _ _) hnR.le
          _ ≤ _ := by nlinarith
      exact h.trans_lt hx
    obtain ⟨j,hj⟩ := (ciInf_lt_iff (hb n w)).1 ha'
    exact ⟨n+j,by omega,hj⟩
