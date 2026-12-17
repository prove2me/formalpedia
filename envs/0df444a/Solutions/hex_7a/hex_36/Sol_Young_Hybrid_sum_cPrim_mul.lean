-- Prove2me | solution 1 for Young.Hybrid.sum_cPrim_mul
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:38.339786+00:00
-- url     : https://prove2.me/submissions/953a24ac-5f70-4098-88b4-8d81d4b10e0b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_40.hex_81.Def_Young_Hybrid_PrimDetect
import Theorems.hex_ae.hex_63.Thm_Young_Hybrid_sum_kerSet_char
import Mathlib

/-!
# Detecting primitivity (Theorem 1.5, stage C: Lemma 4.5)

For `q ≥ 1` there are coefficients `c(u)`, `u ∈ (ℤ/q)ˣ`, with `Σ_u |c(u)| ≤ τ(q)` and
`Σ_u c(u) ψ(u) = 1[ψ primitive]` for every Dirichlet character `ψ` mod `q`.

The paper's formula (4.13) sums `ψ(1 + (q/d) y)` over all `y mod d`, which is off by the
non-units among `1 + (q/d) y` (for instance `q = 2`, `ψ` trivial). We use the units version: let
`K_m = {u ∈ (ℤ/q)ˣ : u ≡ 1 (mod m)}` for `m ∣ q`. Then `|K_m|⁻¹ Σ_{u ∈ K_m} ψ(u) = 1[cond ψ ∣ m]`
(orthogonality on the subgroup `K_m`), and Möbius inversion over `d ∣ q` with `m = q/d` gives
`Σ_{d ∣ q} μ(d) 1[cond ψ ∣ q/d] = 1[cond ψ = q]`.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Young.Hybrid

private theorem sum_moebius_divisors_eq' (n : ℕ) :
    ∑ d ∈ n.divisors, (μ d : ℂ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℂ ↦ f n) (coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at this
  rw [← this, Nat.sum_divisorsAntidiagonal (fun a b ↦ ((μ : ArithmeticFunction ℂ) a) *
    ((ζ : ArithmeticFunction ℂ) b))]
  refine sum_congr rfl fun d hd ↦ ?_
  have h0 : n / d ≠ 0 := by
    have := Nat.mem_divisors.1 hd
    exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero this.2) this.1)
      (Nat.pos_of_mem_divisors hd)).ne'
  simp [h0]

variable {q : ℕ} [NeZero q]



theorem mem_kerSet_iff {m : ℕ} (hm : m ∣ q) (u : (ZMod q)ˣ) :
    u ∈ kerSet q m ↔ u ∈ (ZMod.unitsMap hm).ker := by
  rw [kerSet, mem_filter, MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_def]
  simp [ZMod.castHom_apply]

theorem one_mem_kerSet {m : ℕ} (hm : m ∣ q) : (1 : (ZMod q)ˣ) ∈ kerSet q m :=
  (mem_kerSet_iff hm 1).2 (one_mem _)

theorem card_kerSet_pos {m : ℕ} (hm : m ∣ q) : 0 < (kerSet q m).card :=
  card_pos.2 ⟨1, one_mem_kerSet hm⟩









end Young.Hybrid



open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open Young
open Young.Hybrid
variable {q : ℕ} [NeZero q]

open scoped Classical in
/-- **Lemma 4.5, detection**: `Σ_u c(u) ψ(u) = 1[ψ primitive]`. -/
theorem solution (ψ : DirichletCharacter ℂ q) :
    ∑ u : (ZMod q)ˣ, cPrim q u * ψ u = if ψ.IsPrimitive then 1 else 0 := by
  have hq : q ≠ 0 := NeZero.ne q
  simp only [cPrim, sum_mul]
  rw [sum_comm]
  have step : ∀ d ∈ q.divisors, ∑ u : (ZMod q)ˣ, (μ d : ℂ) / ((kerSet q (q / d)).card : ℂ) *
      (if u ∈ kerSet q (q / d) then 1 else 0) * ψ u =
      (μ d : ℂ) * if ψ.conductor ∣ q / d then 1 else 0 := by
    intro d hd
    have hdq : q / d ∣ q := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd)
    have hc : ((kerSet q (q / d)).card : ℂ) ≠ 0 := by exact_mod_cast (card_kerSet_pos hdq).ne'
    simp_rw [mul_assoc, ite_mul, one_mul, zero_mul, ← mul_sum]
    rw [← sum_filter, show univ.filter (· ∈ kerSet q (q / d)) = kerSet q (q / d) by ext; simp,
      sum_kerSet_char ψ hdq]
    split_ifs
    · field_simp
    · simp
  rw [sum_congr rfl step]
  -- Möbius: `Σ_{d ∣ q} μ(d) 1[c ∣ q/d] = Σ_{d ∣ q/c} μ(d)`.
  set c := ψ.conductor
  have hcq : c ∣ q := ψ.conductor_dvd_level
  have hc0 : c ≠ 0 := ψ.conductor_ne_zero
  obtain ⟨e, he⟩ := hcq
  have he0 : e ≠ 0 := by rintro rfl; simp at he; exact hq he
  have key : ∀ d ∈ q.divisors, (c ∣ q / d ↔ d ∣ e) := by
    intro d hd
    have hd' := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨f, ?_⟩
      have : q = d * (c * f) := by rw [← hf, Nat.mul_div_cancel' hd']
      rw [he] at this
      have : c * e = c * (d * f) := by rw [this]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) this
    · rintro ⟨f, rfl⟩
      refine ⟨f, ?_⟩
      rw [he, show c * (d * f) = d * (c * f) by ring, Nat.mul_div_cancel_left _ hd0]
  have hsub : e.divisors ⊆ q.divisors := Nat.divisors_subset_of_dvd hq ⟨c, by rw [he]; ring⟩
  rw [show ∑ d ∈ q.divisors, (μ d : ℂ) * (if c ∣ q / d then 1 else 0) =
      ∑ d ∈ e.divisors, (μ d : ℂ) by
    rw [← sum_subset hsub (fun d hd hde ↦ ?_)]
    · refine sum_congr rfl fun d hd ↦ ?_
      rw [if_pos ((key d (hsub hd)).2 (Nat.dvd_of_mem_divisors hd)), mul_one]
    · rw [if_neg (fun h ↦ hde (Nat.mem_divisors.2 ⟨(key d hd).1 h, he0⟩)), mul_zero],
    sum_moebius_divisors_eq']
  have : ψ.IsPrimitive ↔ e = 1 := by
    rw [DirichletCharacter.isPrimitive_def]
    show c = q ↔ e = 1
    constructor
    · intro h
      have : c * e = c * 1 := by rw [← he, mul_one]; exact h.symm
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hc0) this
    · rintro rfl; rw [he, mul_one]
  simp only [this]
