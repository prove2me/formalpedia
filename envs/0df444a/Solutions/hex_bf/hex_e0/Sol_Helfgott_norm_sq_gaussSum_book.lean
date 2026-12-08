-- Prove2me | solution 1 for Helfgott.norm_sq_gaussSum_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T09:28:21.04403+00:00
-- url     : https://prove2.me/submissions/bc4e8e13-af66-4cf2-8d7e-7395f2712c70

import Mathlib

open Finset Complex MeasureTheory
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius
open scoped BigOperators

namespace Helfgott

lemma ite_eq_left {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

lemma ite_eq_right {α : Type*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

/-- The additive character `e(t) = exp(2πit)`. -/
noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  simp [Complex.norm_exp]

theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((t : ℂ) - n) * (2 * Real.pi * I) = 0 := by rw [sub_mul, ← hn]; ring
    have := (mul_eq_zero.1 this).resolve_right hpi
    exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem e_nat_mul' (b : ℕ) (t : ℝ) : e (b * t) = e t ^ b := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `∑_{b < m} e(bn/m) = m` if `m ∣ n`, `0` otherwise. -/
theorem sum_e_range (m n : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, e (b * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ b : ℕ, e (b * n / m) = e (n / m) ^ b := fun b => by
    rw [← e_nat_mul']; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have : e ((m : ℝ) * k / m) = 1 := (e_eq_one_iff _).2 ⟨k, by push_cast; field_simp⟩
    push_cast
    simp [this]
  · have hne : e (n / m) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).1 h
      apply hdvd
      have : (n : ℝ) = m * k := by field_simp at hk; linarith
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k : ℝ) < 0 := by exact_mod_cast hneg
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [show (0 : ℝ) < m by positivity]
      have hz : (n : ℤ) = m * k := by exact_mod_cast this
      refine ⟨k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0]; exact hz
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : e (n / m) ^ m = 1 := by
      rw [← e_nat_mul', (e_eq_one_iff _).2 ⟨n, by push_cast; field_simp⟩]
    rw [this]; simp

theorem sum_moebius_divisors (g : ℕ) (_hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, (μ d : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

/-- `Σ_{c < Nt} g(c) = Σ_{c₀ < N} Σ_{j < t} g(c₀ + Nj)`. -/
theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N t : ℕ) :
    ∑ c ∈ range (N * t), g c = ∑ c₀ ∈ range N, ∑ j ∈ range t, g (c₀ + N * j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N * (t + 1) = N * t + N by ring, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [add_comm]

/-- The inner sum: `Σ_{c < Nt} f(c) e(c/Nt) = [t = 1] Σ_{c < N} f(c) e(c/N)` for `f` periodic
mod `N`. -/
theorem sum_periodic_e {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) :
    ∑ c ∈ range (N * t), f c * e (c / (N * t)) =
      if t = 1 then ∑ c ∈ range N, f c * e (c / N) else 0 := by
  have hperk : ∀ b j, f (b + N * j) = f b := by
    intro b j
    induction j with
    | zero => simp
    | succ j ih => rw [show b + N * (j + 1) = (b + N * j) + N by ring, hper, ih]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [sum_range_mul_split]
  have h1 : ∀ c₀ ∈ range N, ∑ j ∈ range t, f (c₀ + N * j) * e (((c₀ + N * j : ℕ) : ℝ) / (N * t)) =
      f c₀ * e (c₀ / (N * t)) * ∑ j ∈ range t, e (j * 1 / t) := by
    intro c₀ _
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hperk, mul_assoc, ← e_add]
    congr 2
    push_cast
    field_simp
  rw [sum_congr rfl h1]
  have h2 := sum_e_range t 1 ht
  simp only [Nat.cast_one] at h2
  rw [← sum_mul, h2]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · rw [ite_eq_right (by rwa [Nat.dvd_one]), ite_eq_right ht1, mul_zero]

/-- **Gauss sum of an induced character**: for `f` periodic mod `N`, completely multiplicative,
and zero off the residues coprime to `N`,
`Σ_{b < Nr, (b, Nr) = 1} f(b) e(b/Nr) = μ(r) f(r) Σ_{c < N} f(c) e(c/N)`. -/
theorem gauss_induced {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hzero : ∀ b, ¬ Nat.Coprime b N → f b = 0) :
    ∑ b ∈ (range (N * r)).filter (fun b => Nat.Coprime b (N * r)), f b * e (b / (N * r)) =
      μ r * f r * ∑ c ∈ range N, f c * e (c / N) := by
  rw [sum_filter]
  -- `[b coprime to Nr] f(b) = Σ_{d ∣ r, d ∣ b} μ(d) f(b)`
  have h1 : ∀ b ∈ range (N * r), (if Nat.Coprime b (N * r) then f b * e (b / (N * r)) else 0) =
      ∑ d ∈ r.divisors, if d ∣ b then (μ d : ℂ) * (f b * e (b / (N * r))) else 0 := by
    intro b _
    have hg : 1 ≤ Nat.gcd r b := Nat.gcd_pos_of_pos_left _ (by omega)
    have hm := sum_moebius_divisors (Nat.gcd r b) hg
    rw [← sum_filter]
    have hfilt : r.divisors.filter (· ∣ b) = (Nat.gcd r b).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, hm]
    by_cases hbN : Nat.Coprime b N
    · by_cases hbr : Nat.gcd r b = 1
      · rw [ite_eq_left hbr, ite_eq_left (Nat.Coprime.mul_right hbN (Nat.coprime_comm.1 hbr)), one_mul]
      · rw [ite_eq_right hbr, zero_mul, ite_eq_right]
        intro h
        exact hbr (Nat.coprime_comm.1 (Nat.Coprime.coprime_mul_left_right h))
    · rw [hzero b hbN, zero_mul]; split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]
  -- the inner sums
  have h2 : ∀ d ∈ r.divisors, (∑ b ∈ range (N * r),
      if d ∣ b then (μ d : ℂ) * (f b * e (b / (N * r))) else 0) =
      if d = r then (μ r : ℂ) * f r * ∑ c ∈ range N, f c * e (c / N) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨t, ht⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range (N * r)).filter (d ∣ ·) =
        (range (N * t)).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hb, ⟨c, rfl⟩⟩
        refine ⟨c, ?_, rfl⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring] at hb
        exact (Nat.mul_lt_mul_left hd0).1 hb
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring]
        exact (Nat.mul_lt_mul_left hd0).2 hc
    rw [himg, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h3 : ∀ c ∈ range (N * t), f (d * c) * e (((d * c : ℕ) : ℝ) / (N * r)) =
        f d * (f c * e (c / (N * t))) := by
      intro c _
      rw [hmul, mul_assoc]
      congr 3
      rw [ht]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    rw [sum_congr rfl h3, ← mul_sum]
    have h4 := sum_periodic_e hN ht1 f hper
    rw [h4]
    by_cases htt : t = 1
    · have hdr : d = r := by rw [ht, htt, mul_one]
      subst hdr
      rw [ite_eq_left htt, ite_eq_left rfl]; ring
    · rw [ite_eq_right htt, mul_zero, mul_zero, ite_eq_right]
      intro hdr
      apply htt
      have : d * t = d * 1 := by rw [← ht, hdr, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd0 this
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show r ≠ 0 by omega]

/-- Sums over `ZMod N` as sums over `0 ≤ c < N`. -/
theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ c ∈ range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]

/-- `stdAddChar (c mod N) = e(c/N)`. -/
theorem stdAddChar_natCast_eq_e {N : ℕ} [NeZero N] (c : ℕ) :
    (ZMod.stdAddChar (c : ZMod N) : ℂ) = e (c / N) := by
  have h := ZMod.stdAddChar_coe (N := N) (c : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, e]
  congr 1
  push_cast
  ring

/-- The Gauss sum `τ(χ) = Σ_{c < N} χ(c) e(c/N)` (Mathlib's `gaussSum` with `stdAddChar`). -/
theorem gaussSum_eq_sum_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar = ∑ c ∈ range N, χ (c : ZMod N) * e (c / N) := by
  rw [gaussSum, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [stdAddChar_natCast_eq_e]

/-- `(χ↑q)(b) = [(b, q) = 1] χ(b)` for `χ` mod `d ∣ q`. -/
theorem changeLevel_apply_natCast {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d)
    (b : ℕ) :
    DirichletCharacter.changeLevel h χ (b : ZMod q) = if Nat.Coprime b q then χ (b : ZMod d) else 0 := by
  split_ifs with hb
  · have := DirichletCharacter.changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime b hb)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h] at this
    exact this
  · apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]



/-- **`|τ(χ)|² = N` for primitive `χ` mod `N`.** -/
theorem norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = N := by
  classical
  set ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar N
  have hconj : ∀ x : ZMod N, (starRingEnd ℂ) (ψ x) = ψ (-x) := by
    intro x
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (by simp [ψ, ZMod.stdAddChar_apply, Circle.norm_coe])]
  set K : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hK : 0 < K := by
    have : ‖χ 1‖ ^ 2 ≤ K :=
      Finset.single_le_sum (f := fun a => ‖χ a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ _)
    rw [map_one, norm_one] at this
    linarith
  -- first evaluation
  have hA1 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = K * ‖τ‖ ^ 2 := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow, ← Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← MulChar.star_apply', norm_star]
  -- second evaluation
  have hA2 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = N * K := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.mul_conj', gaussSum, map_sum, map_mul, AddChar.mulShift_apply, hconj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : ZMod N, ∑ a : ZMod N, ∑ b' : ZMod N,
        χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
        (N : ℂ) * (χ b * (starRingEnd ℂ) (χ b)) := by
      intro b
      rw [Finset.sum_comm]
      have h2 : ∀ b' : ZMod N, ∑ a : ZMod N,
          χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
          χ b * (starRingEnd ℂ) (χ b') * ∑ a : ZMod N, ψ (a * (b - b')) := by
        intro b'
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [show a * (b - b') = a * b + -(a * b') by ring, AddChar.map_add_eq_mul]
        ring
      simp_rw [h2, AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
      simp [Finset.sum_ite_eq]
      ring
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum]
    congr 1
    simp only [K]
    push_cast
    exact Finset.sum_congr rfl fun (b : ZMod N) _ => Complex.mul_conj' _
  have := hA1.symm.trans hA2
  have hK' : K ≠ 0 := hK.ne'
  field_simp at this
  linarith

end Helfgott

open Helfgott

theorem solution {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 =
      if Squarefree (q / ψ.conductor) ∧ Nat.Coprime (q / ψ.conductor) ψ.conductor then (ψ.conductor : ℝ) else 0 := by
  set c := ψ.conductor with hc
  have hc0 : c ≠ 0 := DirichletCharacter.conductor_ne_zero ψ
  have : NeZero c := ⟨hc0⟩
  have hcq : c ∣ q := DirichletCharacter.conductor_dvd_level ψ
  set χ := ψ.primitiveCharacter
  have hψ : DirichletCharacter.changeLevel hcq χ = ψ := DirichletCharacter.changeLevel_primitiveCharacter ψ
  set r := q / c with hr
  have hqr : q = c * r := (Nat.mul_div_cancel' hcq).symm
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, mul_zero] at hqr; exact NeZero.ne q hqr)
  set f : ℕ → ℂ := fun b => χ (b : ZMod c)
  have hτ : gaussSum ψ ZMod.stdAddChar = (μ r : ℂ) * f r * gaussSum χ ZMod.stdAddChar := by
    rw [gaussSum_eq_sum_range, gaussSum_eq_sum_range]
    have h1 : ∑ b ∈ range q, ψ (b : ZMod q) * e (b / q) =
        ∑ b ∈ (range (c * r)).filter (fun b => Nat.Coprime b (c * r)), f b * e (b / (c * r)) := by
      have hqR : (c : ℝ) * r = q := by rw [hqr]; push_cast; ring
      rw [sum_filter, ← hqr, hqR]
      refine sum_congr rfl fun b _ => ?_
      rw [← hψ, changeLevel_apply_natCast]
      split_ifs <;> simp [f]
    rw [h1, gauss_induced (Nat.pos_of_ne_zero hc0) hr1 f]
    · intro b; simp [f]
    · intro a b; simp [f, map_mul]
    · intro b hb; simp only [f]
      apply MulChar.map_nonunit; rwa [ZMod.isUnit_iff_coprime]
  rw [hτ, norm_mul, norm_mul, mul_pow, mul_pow,
    norm_sq_gaussSum_of_isPrimitive (DirichletCharacter.primitiveCharacter_isPrimitive ψ)]
  have hμ : ‖(μ r : ℂ)‖ ^ 2 = if Squarefree r then 1 else 0 := by
    split_ifs with hs
    · have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
      rw [Complex.norm_intCast, ← Int.cast_abs, this]; norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  have hχ : ‖f r‖ ^ 2 = if Nat.Coprime r c then 1 else 0 := by
    split_ifs with hcop
    · have := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfCoprime r hcop)
      rw [ZMod.coe_unitOfCoprime] at this
      simp only [f, this, one_pow]
    · simp only [f]
      rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]; simp
  rw [hμ, hχ]
  split_ifs <;> simp_all


