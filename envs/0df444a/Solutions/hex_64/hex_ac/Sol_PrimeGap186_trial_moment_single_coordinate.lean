-- Prove2me | solution 1 for PrimeGap186.trial_moment_single_coordinate
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:11:38.185812+00:00
-- url     : https://prove2.me/submissions/9aaf55f2-f75b-4fe0-b0e0-16e472aed73a

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
noncomputable section
namespace PrimeGap186.OneRow

variable {N d : ℕ}
abbrev Sig := Multiset ℕ
abbrev Row := ℕ → Sig → ℝ
def rad (x : Fin d → Fin N) := ∑ i, (x i).val
def moment (a t : Fin N → ℝ) (d r : ℕ) (s : Sig) :=
  ∑ x : Fin d → Fin N with rad x = r,
    (∏ i, a (x i)) * angularMonomial s (t ∘ x)
def init : Row := fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0
def advance (a t : Fin N → ℝ) (m : Row) : Row := fun r s =>
  ∑ j : Fin N with j.val ≤ r, a j *
    (s.antidiagonal.map (fun p =>
      (p.1.map (fun e => t j ^ e)).prod * m (r - j.val) p.2)).sum

lemma start (a t : Fin N → ℝ) : moment a t 0 = init := by
  funext r s
  by_cases h : r = 0 <;> simp [moment, rad, angularMonomial, init, h, eq_comm]

lemma nextRow (a t : Fin N → ℝ) (d : ℕ) :
    moment a t (d+1) = advance a t (moment a t d) := by
  funext r s
  unfold moment advance
  rw [Finset.sum_filter, ← Equiv.sum_comp (Fin.consEquiv (n := d) (fun _ => Fin N)),
      Fintype.sum_prod_type, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, rad, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Fin.prod_univ_succ, angularMonomial, Function.comp_apply]
  by_cases hj : j.val ≤ r
  · rw [if_pos hj]
    simp only [Finset.mul_sum, Multiset.sum_map_sum]
    erw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    have he : j.val + (∑ i, (x i).val) = r ↔ (∑ i, (x i).val) = r - j.val := by omega
    by_cases h : (∑ i, (x i).val) = r - j.val
    · erw [if_pos (he.mpr h), if_pos h, Multiset.prod_map_add]
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
      congr 1
      apply Multiset.map_congr rfl
      intro p _
      ring
    · erw [if_neg (mt he.mp h), if_neg h]
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro x _
    exact if_neg (by omega)

def table (a t : Fin N → ℝ) (d : ℕ) : Row :=
  Nat.rec (motive := fun _ => Row) init (fun _ => advance a t) d
theorem table_eq (a t : Fin N → ℝ) (d : ℕ) : table a t d = moment a t d := by
  induction d with
  | zero => exact (start a t).symm
  | succ d ih =>
    rw [nextRow, ← ih]
    rfl
lemma powers (t : ℝ) (s : Sig) : (s.map (fun v => t ^ v)).prod = t ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih => simp [ih,pow_add]
end PrimeGap186.OneRow
open PrimeGap186.OneRow
theorem solution (N : ℕ) (a t : Fin N → ℝ) (r : Fin N) (s : Multiset ℕ) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    M 1 r.val s = a r * t r ^ s.sum := by
  intro M
  have hM : M 1 = moment a t 1 := table_eq a t 1
  rw [hM]
  unfold moment
  rw [Finset.sum_filter, ← Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)).symm]
  simp [Equiv.funUnique,rad,angularMonomial,Fin.ext_iff.symm,powers]
