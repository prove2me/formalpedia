-- Prove2me | solution 1 for PrimeGap186.trial_normalized_signature_grouping
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T14:16:02.407664+00:00
-- url     : https://prove2.me/submissions/5b600f9d-412e-47f2-bd78-cf25de5e2e30

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
noncomputable section
namespace PrimeGap186.Grouped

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
end PrimeGap186.Grouped
open PrimeGap186.Grouped
theorem solution (N d r k : ℕ) (a t : Fin N → ℝ) (z : ℝ)
    (c : Fin k → ℝ) (sig : Fin k → Multiset ℕ) :
    let M := fun (a : Fin N → ℝ) n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let f := fun p : Fin k × Fin k => sig p.1 + sig p.2
    (∑ b, ∑ e, c b * c e * M (fun j => z * a j) d r (sig b + sig e)) =
      z ^ d * ∑ s ∈ Finset.univ.image f,
        (∑ p : Fin k × Fin k with f p = s, c p.1 * c p.2) * M a d r s := by
  intro M f
  have scale (s : Multiset ℕ) : M (fun j => z * a j) d r s = z ^ d * M a d r s := by
    change table (fun j => z * a j) t d r s = z ^ d * table a t d r s
    rw [table_eq, table_eq]
    unfold moment
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  let g := fun p : Fin k × Fin k => c p.1 * c p.2
  have regroup : (∑ s ∈ Finset.univ.image f,
        (∑ p : Fin k × Fin k with f p = s, g p) * M a d r s) =
        ∑ p : Fin k × Fin k, g p * M a d r (f p) := by
    simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem f hp)]
  rw [regroup,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp [f,g]
  rw [scale,mul_left_comm]
