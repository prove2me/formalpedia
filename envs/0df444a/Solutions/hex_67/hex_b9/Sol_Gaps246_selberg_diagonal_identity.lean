-- Prove2me | solution 1 for Gaps246.selberg_diagonal_identity
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T06:02:43.736482+00:00
-- url     : https://prove2.me/submissions/ed8bc4c4-a2f0-4998-a7ed-e2889c3c609c

import Definitions.hex_33.hex_02.Def_PG246_SelbergDiagonal
import Mathlib
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0. Divisor interval and Möbius lemmas adapted
from PrimeGapsLib ForMathlib/NumberTheory. New finite sum assembly below.
-/
section


open Finset

namespace Nat

/-- The finset of divisors between `d₀` and `d`, i.e. `{r : d₀ ∣ r ∧ r ∣ d}`, except if `d = 0` in
which case we return `∅`. -/
def divisorsBetween (d₀ d : ℕ) : Finset ℕ := if d₀ ∣ d then (d / d₀).divisors.image (d₀ * ·) else ∅

@[simp] theorem mem_divisorsBetween_iff {d₀ d r : ℕ} :
    r ∈ divisorsBetween d₀ d ↔ d ≠ 0 ∧ d₀ ∣ r ∧ r ∣ d := by
  simp_rw [divisorsBetween, mem_ite, mem_image, mem_divisors, notMem_empty, imp_false,
    not_not, Nat.div_ne_zero_iff]
  refine ⟨fun h ↦ by aesop, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  have h₄ := h₂.trans h₃
  exact ⟨fun _ ↦ ⟨r / d₀, ⟨div_dvd_div h₂ h₃, ne_zero_of_dvd_ne_zero h₁ h₄,
    le_of_dvd (by grind) h₄⟩, Nat.mul_div_cancel' h₂⟩, h₄⟩

end Nat

open Nat Finset


namespace ArithmeticFunction

open Moebius


theorem sum_divisors_moebius {d : ℕ} : ∑ e ∈ d.divisors, μ e = if d = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]


theorem sum_divisors_coe_moebius {α : Type*} [Ring α] {d : ℕ} :
    ∑ e ∈ d.divisors, (μ e : α) = if d = 1 then 1 else 0 := by
  simp [← Int.cast_sum, sum_divisors_moebius]

theorem sum_divisorsBetween_moebius {d e : ℕ} (h₁ : d ∣ e) (h₂ : Squarefree e) :
    ∑ r ∈ d.divisorsBetween e, μ r = if d = e then μ d else 0 := by
  have hd₀ : d ≠ 0 := ne_zero_of_dvd_ne_zero h₂.ne_zero h₁
  have h₃ {r : ℕ} (hr : r ∈ (e / d).divisors) : μ (d * r) = μ d * μ r :=
    isMultiplicative_moebius.map_mul_of_coprime <| Nat.coprime_of_squarefree_mul <| h₂.squarefree_of_dvd <|
      (dvd_div_iff_mul_dvd h₁).mp (And.left <| by simpa using hr)
  rw [divisorsBetween, if_pos h₁, sum_image (mul_right_injective₀ hd₀).injOn]
  simp_rw +contextual [h₃]
  rw [← mul_sum, sum_divisors_moebius]
  simp only [Nat.div_eq_iff_eq_mul_right (by positivity) h₁]
  grind

theorem sum_divisorsBetween_coe_moebius {α : Type*} [Ring α]
    {d e : ℕ} (h₁ : d ∣ e) (h₂ : Squarefree e) :
    ∑ r ∈ d.divisorsBetween e, (μ r : α) = if d = e then μ d else 0 := by
  rw [← Int.cast_sum, sum_divisorsBetween_moebius h₁ h₂]

end ArithmeticFunction
end
open Finset
open scoped ArithmeticFunction.Moebius

theorem solution (k N : ℕ) (δ θ ε : ℝ) (F : EuclideanSpace ℝ (Fin k) → ℝ) :
    PG246Weights.independentMass k N δ θ ε F = PG246Weights.diagonalMass k N δ θ ε F := by
  classical
  let D := PG246Weights.domain k N δ θ ε
  let P := fun (d : Fin k → ℕ) => ∏ i, (d i : ℝ)
  let H := fun (d : Fin k → ℕ) => ∏ i, ((d i).totient : ℝ)
  let M := fun (d : Fin k → ℕ) => ∏ i, (μ (d i) : ℝ)
  let f := fun (d : Fin k → ℕ) => F (WithLp.toLp 2 (fun i ↦ Real.log (d i) / Real.log (PG246Weights.radius N δ θ)))
  let L := PG246Weights.lambdaEps k N δ θ ε F
  let dv := fun (u d : Fin k → ℕ) => ∀ i, u i ∣ d i
  have pos (d) (hd : d ∈ D) (i) : 0 < d i := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp (mem_filter.mp hd).1).1 i)).1
  have sqf (d) (hd : d ∈ D) (i) : Squarefree (d i) := by
    unfold D PG246Weights.domain PG246Weights.tuples at hd
    exact (mem_filter.mp hd).2.2.squarefree_of_dvd (dvd_prod_of_mem d (mem_univ i))
  have down (r) (hr : r ∈ D) (d) (hd : dv d r) : d ∈ D := by
    unfold D PG246Weights.domain PG246Weights.tuples at hr ⊢
    obtain ⟨hr, hc, hsq⟩ := mem_filter.mp hr
    obtain ⟨hp, hb⟩ := mem_filter.mp hr
    have hdr : ∏ i, d i ∣ ∏ i, r i := prod_dvd_prod_of_dvd _ _ fun i _ => hd i
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hdr).trans hb⟩,
      hc.coprime_dvd_left hdr, hsq.squarefree_of_dvd hdr⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    have hi := mem_Icc.mp (Fintype.mem_piFinset.mp hp i)
    exact mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (hd i) hi.1, (Nat.le_of_dvd hi.1 (hd i)).trans hi.2⟩
  have pp (d) (hd : d ∈ D) : 0 < P d := prod_pos fun i _ => Nat.cast_pos.mpr (pos d hd i)
  have ph (d) (hd : d ∈ D) : 0 < H d := prod_pos fun i _ => Nat.cast_pos.mpr (Nat.totient_pos.mpr (pos d hd i))
  have inv (u r) (hr : r ∈ D) :
      (∑ d ∈ D, if dv u d ∧ dv d r then M d else 0) = if u = r then M u else 0 := by
    rw [← sum_filter]
    have eq : D.filter (fun d => dv u d ∧ dv d r) =
        Fintype.piFinset (fun i => (u i).divisorsBetween (r i)) := by
      ext d
      rw [mem_filter, Fintype.mem_piFinset]
      constructor
      · exact fun ⟨_,h1,h2⟩ i => Nat.mem_divisorsBetween_iff.mpr ⟨(pos r hr i).ne', h1 i, h2 i⟩
      · intro hh
        have h2 : dv d r := fun i => (Nat.mem_divisorsBetween_iff.mp (hh i)).2.2
        exact ⟨down r hr d h2, fun i => (Nat.mem_divisorsBetween_iff.mp (hh i)).2.1,h2⟩
    rw [eq]
    unfold M
    rw [← prod_univ_sum (fun i => (u i).divisorsBetween (r i)) (fun _ m => (μ m : ℝ))]
    by_cases h : u = r
    · subst u
      rw [if_pos rfl]
      exact prod_congr rfl fun i _ => by rw [ArithmeticFunction.sum_divisorsBetween_coe_moebius (dvd_refl _) (sqf r hr i), if_pos rfl]
    rw [if_neg h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    apply prod_eq_zero (mem_univ i)
    by_cases hdiv : u i ∣ r i
    · rw [ArithmeticFunction.sum_divisorsBetween_coe_moebius hdiv (sqf r hr i), if_neg hi, Int.cast_zero]
    · simp [Nat.divisorsBetween,hdiv]
  let g := fun u d => if dv u d then L d / P d else 0
  have transform (u) (hu : u ∈ D) : (∑ d ∈ D, g u d) = M u * (1 / H u * f u) := by
    have lam (d) (hd : d ∈ D) :
        L d / P d = M d * ∑ r ∈ D with dv d r, (1 / H r * f r) := by
      unfold L PG246Weights.lambdaEps
      rw [prod_mul_distrib]
      change M d * P d * _ / P d = _
      have hpd := pp d hd
      change M d * P d * (∑ r ∈ D with dv d r, (1 / H r * f r)) / P d = _
      field_simp
    calc
      _ = ∑ d ∈ D, ∑ r ∈ D, (if dv u d ∧ dv d r then M d else 0) * (1 / H r * f r) := by
        refine sum_congr rfl fun d hd => ?_
        unfold g
        rw [lam d hd, sum_filter, mul_sum]
        by_cases h : dv u d <;> simp [h,ite_mul,mul_ite]
      _ = ∑ r ∈ D, (if u = r then M u else 0) * (1 / H r * f r) := by
        rw [sum_comm]
        exact sum_congr rfl fun r hr => by rw [← sum_mul, inv u r hr]
      _ = _ := by simp [ite_mul,hu]
  have entry (d) (hd : d ∈ D) (e) (he : e ∈ D) :
      L d * L e / (∏ i, (Nat.lcm (d i) (e i) : ℝ)) =
        ∑ u ∈ D, H u * g u d * g u e := by
    let G := fun i => Nat.gcd (d i) (e i)
    have pg (i) : 0 < G i := Nat.gcd_pos_of_pos_left _ (pos d hd i)
    have eq : D.filter (fun u => dv u d ∧ dv u e) =
        Fintype.piFinset (fun i => (G i).divisors) := by
      ext u
      rw [mem_filter,Fintype.mem_piFinset]
      constructor
      · exact fun ⟨_,h1,h2⟩ i => Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (h1 i) (h2 i), (pg i).ne'⟩
      · intro hh
        have hv (i) := Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp (hh i)).1
        exact ⟨down d hd u (fun i => (hv i).1),fun i => (hv i).1,fun i => (hv i).2⟩
    have ht : (∑ u ∈ D with dv u d ∧ dv u e, H u) = P G := by
      rw [eq]
      unfold H P
      rw [← prod_univ_sum (fun i => (G i).divisors) (fun _ m => ((Nat.totient m) : ℝ))]
      exact prod_congr rfl fun i _ => by rw [← Nat.cast_sum,Nat.sum_totient]
    have hmul : P G * (∏ i, (Nat.lcm (d i) (e i) : ℝ)) = P d * P e := by
      unfold P G
      rw [← prod_mul_distrib, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by exact_mod_cast Nat.gcd_mul_lcm (d i) (e i)
    symm
    calc
      _ = ∑ u ∈ D with dv u d ∧ dv u e, H u * (L d / P d) * (L e / P e) := by
        rw [sum_filter]
        refine sum_congr rfl fun u _ => ?_
        by_cases h1 : dv u d <;> by_cases h2 : dv u e <;> simp [g,h1,h2]
      _ = _ := by
        rw [← sum_mul, ← sum_mul, ht]
        have hl : 0 < ∏ i, (Nat.lcm (d i) (e i) : ℝ) :=
          prod_pos fun i _ => Nat.cast_pos.mpr (Nat.lcm_pos (pos d hd i) (pos e he i))
        have hd' := pp d hd
        have he' := pp e he
        field_simp
        grind
  unfold PG246Weights.independentMass PG246Weights.diagonalMass
  congr 1
  calc
    _ = ∑ d ∈ D, ∑ e ∈ D, ∑ u ∈ D, H u * g u d * g u e :=
      sum_congr rfl fun d hd => sum_congr rfl fun e he => entry d hd e he
    _ = ∑ u ∈ D, H u * (∑ d ∈ D, g u d)^2 := by
      simp_rw [show ∀ d, (∑ e ∈ D, ∑ u ∈ D, H u * g u d * g u e) =
          ∑ u ∈ D, ∑ e ∈ D, H u * g u d * g u e from fun _ => sum_comm]
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      have hd : H u * (∑ d ∈ D, g u d) = ∑ d ∈ D, H u * g u d := by rw [mul_sum]
      rw [pow_two, ← mul_assoc, hd, sum_mul]
      exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
    _ = _ := by
      refine sum_congr rfl fun u hu => ?_
      have hm : M u ^ 2 = 1 := by
        unfold M
        rw [← prod_pow]
        exact prod_eq_one fun i _ => by rw [← Int.cast_pow, ArithmeticFunction.moebius_sq_eq_one_of_squarefree (sqf u hu i), Int.cast_one]
      change H u * (∑ d ∈ D, g u d)^2 = f u ^ 2 / H u
      rw [transform u hu, mul_pow, hm]
      have hp := ph u hu
      field_simp
