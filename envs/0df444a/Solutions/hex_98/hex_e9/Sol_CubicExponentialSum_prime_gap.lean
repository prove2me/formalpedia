-- Prove2me | solution 1 for CubicExponentialSum.prime_gap
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T09:33:55.974084+00:00
-- url     : https://prove2.me/submissions/471fb744-362c-4ddc-a875-fdb980d9ecf7

import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.NumberTheory.GaussSum
import Mathlib.RingTheory.RootsOfUnity.Complex

set_option autoImplicit false

namespace CubicExponentialSum

open scoped BigOperators

/-- The complete cubic additive sum modulo a positive integer. -/
private noncomputable def wave (n : ℕ) [NeZero n] (a : ZMod n) : ℂ :=
  ∑ x : ZMod n, ZMod.stdAddChar (a * x ^ 3)

/-- A cubic multiplicative character cuts out the subgroup of nonzero cubes. -/
private theorem exists_cubic_character (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ χ : MulChar (ZMod p) ℂ, χ ≠ 1 ∧ χ ^ 3 = 1 ∧
      ∀ x : ZMod p, x ≠ 0 → ((∃ y : ZMod p, y ^ 3 = x) ↔ χ x = 1) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hprim : IsPrimitiveRoot ζ 3 := by
    simpa [ζ] using Complex.isPrimitiveRoot_exp 3 (by decide)
  let z : ℂˣ := (hprim.isUnit (by decide)).unit
  have hz : (z : ℂ) = ζ := IsUnit.unit_spec _
  have hdiv : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  have hzroot : z ∈ rootsOfUnity (Fintype.card (ZMod p)ˣ) ℂ := by
    rw [mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, hz, Units.val_one]
    exact (hprim.pow_eq_one_iff_dvd _).mpr hdiv
  let χ : MulChar (ZMod p) ℂ := MulChar.ofRootOfUnity hzroot hg
  have hχg : χ g = ζ := (MulChar.ofRootOfUnity_spec hzroot hg).trans hz
  have hχthree : χ ^ 3 = 1 := by
    apply (MulChar.eq_iff hg _ _).2
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, hχg]
    exact hprim.pow_eq_one
  refine ⟨χ, ?_, hχthree, fun x hx => ⟨?_, ?_⟩⟩
  · intro hχ
    have hz1 : ζ = 1 := by rw [← hχg, hχ, MulChar.one_apply_coe]
    have : 3 ∣ 1 := (hprim.pow_eq_one_iff_dvd 1).mp (by simpa using hz1)
    omega
  · rintro ⟨y, rfl⟩
    rw [map_pow, ← MulChar.pow_apply' χ (by decide), hχthree, MulChar.one_apply]
    exact isUnit_iff_ne_zero.mpr fun h => hx (by simp [h])
  · intro hxχ
    let xunit := Units.mk0 x hx
    obtain ⟨k, hk⟩ : xunit ∈ Submonoid.powers g := by
      rw [mem_powers_iff_mem_zpowers]
      exact hg _
    have hval : (g : ZMod p) ^ k = x := by
      simpa [xunit] using congrArg (fun a : (ZMod p)ˣ => (a : ZMod p)) hk
    have hpow : ζ ^ k = 1 := by
      rw [← hχg, ← map_pow, hval, hxχ]
    obtain ⟨m, hm⟩ := (hprim.pow_eq_one_iff_dvd k).mp hpow
    refine ⟨(g : ZMod p) ^ m, ?_⟩
    rw [← pow_mul, mul_comm m 3, ← hm, hval]


private theorem cubic_inv_eq_sq {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ^ 3 = 1) : χ⁻¹ = χ ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_succ'] using hχ

private theorem card_cube_fiber_zero (p : ℕ) [Fact p.Prime] :
    Fintype.card {x : ZMod p // x ^ 3 = 0} = 1 := by
  apply Fintype.card_eq_one_iff.mpr
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro u
  apply Subtype.ext
  by_contra hu
  exact pow_ne_zero 3 hu u.property

private theorem card_cube_fiber_of_cube (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    {y a : ZMod p} (hy : y ≠ 0) (ha : a ^ 3 = y) :
    Fintype.card {x : ZMod p // x ^ 3 = y} = 3 := by
  classical
  let f : (ZMod p)ˣ →* (ZMod p)ˣ := powMonoidHom 3
  let a' := Units.mk0 a (fun h => hy (by simpa [h] using ha.symm))
  have hva : (f a' : ZMod p) = y := by simpa [f, a'] using ha
  let e : {x : ZMod p // x ^ 3 = y} ≃ (f ⁻¹' {f a'}) :=
    { toFun := fun x => ⟨Units.mk0 x.1 (fun h => hy (by simpa [h] using x.2.symm)), by
        change f _ = f a'
        apply Units.ext
        rw [hva]
        simpa [f] using x.2⟩
      invFun := fun u => ⟨u.1.val, by
        have hu : f u.val = f a' := u.property
        have huv := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) hu
        rw [hva] at huv
        simpa [f] using huv⟩
      left_inv := fun x => Subtype.ext (by rfl)
      right_inv := fun u => Subtype.ext (Units.ext (by rfl)) }
  have hcd : Nat.card f.ker = 3 := by
    change Nat.card (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).ker = 3
    rw [IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units, Nat.gcd_eq_right]
    omega
  exact Nat.card_eq_fintype_card.symm.trans
    ((Nat.card_congr (e.trans (f.fiberEquivKer a'))).trans hcd)

private theorem cast_card_cube_fiber (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ 3 = 1)
    (hker : ∀ x : ZMod p, x ≠ 0 → ((∃ y : ZMod p, y ^ 3 = x) ↔ χ x = 1))
    (y : ZMod p) :
    (Fintype.card {x : ZMod p // x ^ 3 = y} : ℂ) = 1 + χ y + χ⁻¹ y := by
  by_cases hy : y = 0
  · subst y
    simp [MulChar.map_zero]
  by_cases hχy : χ y = 1
  · obtain ⟨a, ha⟩ := (hker y hy).mpr hχy
    rw [card_cube_fiber_of_cube p hp hy ha, hχy, MulChar.inv_apply_eq_inv', hχy]
    norm_num
  · let : IsEmpty {x : ZMod p // x ^ 3 = y} :=
      ⟨fun z => hχy ((hker y hy).mp ⟨z.1, z.2⟩)⟩
    have hc3 : χ y ^ 3 = 1 := by
      rw [← MulChar.pow_apply' χ (by decide), hχ, MulChar.one_apply (isUnit_iff_ne_zero.mpr hy)]
    have hzero : χ y ^ 2 + χ y + 1 = 0 := by
      have hprod : (χ y - 1) * (χ y ^ 2 + χ y + 1) = 0 := by
        linear_combination hc3
      exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hχy)
    have hcard : Fintype.card {x : ZMod p // x ^ 3 = y} = 0 :=
      Fintype.card_eq_zero
    rw [hcard, Nat.cast_zero, cubic_inv_eq_sq χ hχ,
      MulChar.pow_apply' χ (by decide : (2 : ℕ) ≠ 0)]
    linear_combination -hzero

/-- Decompose the cubic wave into the Gauss sums of a cubic character and its inverse. -/
private theorem wave_eq_gauss (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ 3 = 1)
    (hker : ∀ x : ZMod p, x ≠ 0 → ((∃ y : ZMod p, y ^ 3 = x) ↔ χ x = 1))
    {a : ZMod p} (ha : a ≠ 0) :
    wave p a = gaussSum χ (ZMod.stdAddChar.mulShift a) +
      gaussSum χ⁻¹ (ZMod.stdAddChar.mulShift a) := by
  classical
  let ψ := ZMod.stdAddChar.mulShift a
  change (∑ x : ZMod p, ψ (x ^ 3)) = gaussSum χ ψ + gaussSum χ⁻¹ ψ
  have hsum : ∑ y : ZMod p, ψ y = 0 :=
    AddChar.sum_eq_zero_of_ne_one ((ZMod.isPrimitive_stdAddChar p) ha)
  symm
  calc
    _ = (∑ y : ZMod p, ψ y) + (gaussSum χ ψ + gaussSum χ⁻¹ ψ) := by rw [hsum, zero_add]
    _ = ∑ y : ZMod p, (1 + χ y + χ⁻¹ y) * ψ y := by
      simp [gaussSum, add_mul, Finset.sum_add_distrib, add_assoc]
    _ = ∑ y : ZMod p, ∑ z : {x : ZMod p // x ^ 3 = y}, ψ ((z : ZMod p) ^ 3) := by
      apply Finset.sum_congr rfl
      intro y _
      have hcongr : ∀ z : {x : ZMod p // x ^ 3 = y}, ψ ((z : ZMod p) ^ 3) = ψ y :=
        fun z => congrArg ψ z.property
      simp_rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        cast_card_cube_fiber p hp χ hχ hker]
    _ = _ := Fintype.sum_fiberwise (fun x : ZMod p => x ^ 3) (fun x => ψ (x ^ 3))

/-- The complex Gauss sum of a nontrivial multiplicative character and a nonzero standard
additive shift has the usual square-root magnitude. -/
private theorem gauss_norm_eq_sqrt (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
    {a : ZMod p} (ha : a ≠ 0) :
    ‖gaussSum χ (ZMod.stdAddChar.mulShift a)‖ = Real.sqrt p := by
  let ψ := ZMod.stdAddChar.mulShift a
  let g := gaussSum χ ψ
  have hψ : ψ.IsPrimitive :=
    AddChar.IsPrimitive.of_ne_one ((ZMod.isPrimitive_stdAddChar p) ha)
  have hprod : g * star g = (p : ℂ) := by
    change gaussSum χ ψ * star (gaussSum χ ψ) = _
    rw [star_gaussSum_eq, gaussSum_mul_gaussSum_eq_card hχ hψ, ZMod.card]
  change g * (starRingEnd ℂ) g = _ at hprod
  rw [Complex.mul_conj] at hprod
  have hsq : ‖g‖ ^ 2 = (p : ℝ) := by
    rw [Complex.sq_norm]
    exact_mod_cast hprod
  change ‖g‖ = Real.sqrt p
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- The sum of the two cubic Gauss sums has magnitude at most twice the square root. -/
private theorem norm_wave_le_two_sqrt_of_mod_three_eq_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    {a : ZMod p} (ha : a ≠ 0) : ‖wave p a‖ ≤ 2 * Real.sqrt p := by
  obtain ⟨χ, hχne, hχthree, hker⟩ := exists_cubic_character p hp
  have hχine : χ⁻¹ ≠ 1 := by simpa using hχne
  rw [wave_eq_gauss p hp χ hχthree hker ha]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [gauss_norm_eq_sqrt p hχne ha, gauss_norm_eq_sqrt p hχine ha, two_mul]

end CubicExponentialSum
open scoped BigOperators
open Finset

namespace CubicExponentialSum

private abbrev CubicTriple (p : ℕ) := ZMod p × ZMod p × ZMod p

private def cubicTripleValue {p : ℕ} (a g : ZMod p) (x : CubicTriple p) : ZMod p :=
  a * x.1 ^ 3 + (a * g) * x.2.1 ^ 3 + (a * g ^ 2) * x.2.2 ^ 3

private def cubicTripleCount {p : ℕ} [NeZero p] (a g t : ZMod p) : ℕ :=
  (univ.filter fun x : CubicTriple p => cubicTripleValue a g x = t).card

section Prime

variable {p : ℕ} [Fact p.Prime]

private def cubicTripleRotate (g : (ZMod p)ˣ) : CubicTriple p ≃ CubicTriple p where
  toFun x := (↑g * x.2.2, x.1, x.2.1)
  invFun x := (x.2.1, x.2.2, ↑g⁻¹ * x.1)
  left_inv x := by
    rcases x with ⟨x, y, z⟩
    simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := by
    rcases x with ⟨x, y, z⟩
    simp only [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private theorem cubicTripleValue_rotate (a : ZMod p) (g : (ZMod p)ˣ)
    (x : CubicTriple p) :
    cubicTripleValue a ↑g (cubicTripleRotate g x) = ↑g * cubicTripleValue a ↑g x := by
  simp only [cubicTripleValue, cubicTripleRotate, Equiv.coe_fn_mk]
  ring

private theorem cubicTripleCount_rotate (a : ZMod p) (g : (ZMod p)ˣ) (t : ZMod p) :
    cubicTripleCount a ↑g (↑g * t) = cubicTripleCount a ↑g t := by
  classical
  unfold cubicTripleCount
  symm
  apply Finset.card_bij (fun x _ => cubicTripleRotate g x)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rw [cubicTripleValue_rotate, hx]
  · intro x _ y _ hxy
    exact (cubicTripleRotate g).injective hxy
  · intro y hy
    simp only [mem_filter, mem_univ, true_and] at hy
    refine ⟨(cubicTripleRotate g).symm y, ?_, Equiv.apply_symm_apply _ _⟩
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    have h := cubicTripleValue_rotate a g ((cubicTripleRotate g).symm y)
    rw [Equiv.apply_symm_apply, hy] at h
    exact (mul_left_cancel₀ g.ne_zero h).symm

private theorem cubicTripleCount_of_ne_zero (a : ZMod p) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g)
    {t : ZMod p} (ht : t ≠ 0) :
    cubicTripleCount a ↑g t = cubicTripleCount a ↑g 1 := by
  obtain ⟨k, hk⟩ := hg (Units.mk0 t ht)
  have hcast : (↑g : ZMod p) ^ k = t := by
    simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hk
  rw [← hcast]
  clear hcast hk ht t
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', cubicTripleCount_rotate, ih]

private theorem sum_cubicTripleCount (a g : ZMod p) :
    (∑ t : ZMod p, cubicTripleCount a g t) = p ^ 3 := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (univ : Finset (CubicTriple p))) (t := (univ : Finset (ZMod p)))
    (f := cubicTripleValue a g) (fun _ _ => mem_univ _)
  simpa [cubicTripleCount, CubicTriple, Fintype.card_prod, ZMod.card, pow_succ, mul_assoc] using h.symm

private theorem sum_wave_product_by_count (ψ : AddChar (ZMod p) ℂ) (a g : ZMod p) :
    (∑ x : ZMod p, ψ (a * x ^ 3)) *
        (∑ x : ZMod p, ψ ((a * g) * x ^ 3)) *
        (∑ x : ZMod p, ψ ((a * g ^ 2) * x ^ 3)) =
      ∑ t : ZMod p, (cubicTripleCount a g t : ℂ) * ψ t := by
  classical
  calc
    _ = ∑ x : CubicTriple p, ψ (cubicTripleValue a g x) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact Finset.sum_congr rfl fun z _ => by
        simp only [cubicTripleValue, AddChar.map_add_eq_mul]
    _ = _ := by
      have h := Finset.sum_fiberwise_of_maps_to'
        (s := (univ : Finset (CubicTriple p))) (t := (univ : Finset (ZMod p)))
        (g := cubicTripleValue a g) (fun _ _ => mem_univ _) (fun t => ψ t)
      simpa [cubicTripleCount, nsmul_eq_mul] using h.symm

private theorem cyclic_product_eq_count_sub (ψ : AddChar (ZMod p) ℂ)
    (hψ : ∑ t : ZMod p, ψ t = 0) (a : ZMod p) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    (∑ x : ZMod p, ψ (a * x ^ 3)) *
        (∑ x : ZMod p, ψ ((a * ↑g) * x ^ 3)) *
        (∑ x : ZMod p, ψ ((a * (↑g : ZMod p) ^ 2) * x ^ 3)) =
      ((cubicTripleCount a ↑g 0 : ℤ) - cubicTripleCount a ↑g 1 : ℤ) := by
  classical
  rw [sum_wave_product_by_count]
  have H (t : ZMod p) :
      (cubicTripleCount a ↑g t : ℂ) =
        (if t = 0 then (cubicTripleCount a ↑g 0 : ℂ) - cubicTripleCount a ↑g 1 else 0) +
          cubicTripleCount a ↑g 1 := by
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht, cubicTripleCount_of_ne_zero a g hg ht]
  let c₀ : ℂ := cubicTripleCount a ↑g 0
  let c₁ : ℂ := cubicTripleCount a ↑g 1
  calc
    _ = ∑ t : ZMod p, ((if t = 0 then c₀ - c₁ else 0) + c₁) * ψ t := by
      exact Finset.sum_congr rfl fun t _ => congrArg (· * ψ t) (H t)
    _ = _ := by
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hpin : (∑ t : ZMod p,
          (if t = 0 then c₀ - c₁ else 0) * ψ t) = c₀ - c₁ := by
        simp [ite_mul]
      rw [hpin, ← Finset.mul_sum, hψ, mul_zero, add_zero]
      dsimp [c₀, c₁]
      push_cast
      rfl

private theorem dvd_cubicTripleCount_sub (a : ZMod p) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    (p : ℤ) ∣ (cubicTripleCount a ↑g 0 : ℤ) - cubicTripleCount a ↑g 1 := by
  classical
  let c₀ : ℤ := cubicTripleCount a ↑g 0
  let c₁ : ℤ := cubicTripleCount a ↑g 1
  have H (t : ZMod p) :
      (cubicTripleCount a ↑g t : ℤ) = (if t = 0 then c₀ - c₁ else 0) + c₁ := by
    by_cases ht : t = 0
    · simp [ht, c₀, c₁]
    · simp [ht, c₁, cubicTripleCount_of_ne_zero a g hg ht]
  have htotal : ∑ t : ZMod p, (cubicTripleCount a ↑g t : ℤ) = (p : ℤ) ^ 3 := by
    exact_mod_cast sum_cubicTripleCount a (↑g : ZMod p)
  simp_rw [H, Finset.sum_add_distrib] at htotal
  simp [ZMod.card] at htotal
  change (p : ℤ) ∣ c₀ - c₁
  refine ⟨(p : ℤ) ^ 2 - c₁, ?_⟩
  linear_combination htotal

private theorem norm_ge_quarter_of_dvd {m : ℤ} {A B C : ℂ}
    (hprod : A * B * C = (m : ℂ)) (hm : m ≠ 0) (hdvd : (p : ℤ) ∣ m)
    (hB : ‖B‖ ≤ 2 * Real.sqrt p) (hC : ‖C‖ ≤ 2 * Real.sqrt p) :
    (1 / 4 : ℝ) ≤ ‖A‖ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hlow : (p : ℝ) ≤ ‖A‖ * ‖B‖ * ‖C‖ := by
    rw [← norm_mul, ← norm_mul, hprod]
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by
      intro h
      apply hm
      simp [hk, h]
    have h1 : (1 : ℝ) ≤ ‖(k : ℂ)‖ := by
      rw [Complex.norm_intCast, ← Int.cast_abs]
      have hpos : (0 : ℤ) < |k| := abs_pos.mpr hk0
      have hone : (1 : ℤ) ≤ |k| := by omega
      exact_mod_cast hone
    rw [hk, Int.cast_mul, norm_mul, Int.cast_natCast, Complex.norm_natCast]
    simpa using (mul_le_mul_of_nonneg_left h1 hp0.le)
  have hfactor : ‖B‖ * ‖C‖ ≤ 4 * p := by
    calc
      _ ≤ (2 * Real.sqrt p) * (2 * Real.sqrt p) :=
        mul_le_mul hB hC (norm_nonneg _) (by positivity)
      _ = _ := by nlinarith [Real.sq_sqrt hp0.le]
  have hbound : (p : ℝ) ≤ ‖A‖ * (4 * p) :=
    hlow.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hfactor (norm_nonneg _))
  by_contra! hlt
  have : ‖A‖ * (4 * p) < (1 / 4 : ℝ) * (4 * p) :=
    mul_lt_mul_of_pos_right hlt (by positivity)
  linarith

private theorem norm_prime_wave_ge_quarter_of_count_ne (ψ : AddChar (ZMod p) ℂ)
    (hψ : ∑ t : ZMod p, ψ t = 0) (a : ZMod p) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g)
    (hcount : cubicTripleCount a ↑g 0 ≠ cubicTripleCount a ↑g 1)
    (hB : ‖∑ x : ZMod p, ψ ((a * ↑g) * x ^ 3)‖ ≤ 2 * Real.sqrt p)
    (hC : ‖∑ x : ZMod p, ψ ((a * (↑g : ZMod p) ^ 2) * x ^ 3)‖ ≤ 2 * Real.sqrt p) :
    (1 / 4 : ℝ) ≤ ‖∑ x : ZMod p, ψ (a * x ^ 3)‖ := by
  refine norm_ge_quarter_of_dvd (cyclic_product_eq_count_sub ψ hψ a g hg) ?_
    (dvd_cubicTripleCount_sub a g hg) hB hC
  exact sub_ne_zero.mpr (by exact_mod_cast hcount)

private theorem exists_cubic_wave_generator :
    ∃ g : (ZMod p)ˣ, ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g :=
  IsCyclic.exists_monoid_generator

end Prime
end CubicExponentialSum

namespace CubicExponentialSum

open MulAction

private def scaleTriple {F : Type*} [Mul F] (u : F) (x : F × F × F) : F × F × F :=
  (u * x.1, u * x.2.1, u * x.2.2)

private theorem scaleTriple_mul {F : Type*} [Semigroup F] (u v : F) (x : F × F × F) :
    scaleTriple u (scaleTriple v x) = scaleTriple (u * v) x := by
  simp [scaleTriple, mul_assoc]

private theorem scaleTriple_one {F : Type*} [MulOneClass F] (x : F × F × F) :
    scaleTriple 1 x = x := by
  simp [scaleTriple]

private def fiberScale {F : Type*} [Field F] (f : F × F × F → F) (t : F) (w : Fˣ)
    (h : ∀ x, f (scaleTriple (w : F) x) = f x) :
    Equiv.Perm {x // f x = t} where
  toFun x := ⟨scaleTriple (w : F) x.1, (h x.1).trans x.2⟩
  invFun x := ⟨scaleTriple (↑(w⁻¹) : F) x.1, by
    have hs := h (scaleTriple (↑(w⁻¹) : F) x.1)
    rw [scaleTriple_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      scaleTriple_one, x.2] at hs
    exact hs.symm⟩
  left_inv x := Subtype.ext (by
    simp only [scaleTriple_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, scaleTriple_one])
  right_inv x := Subtype.ext (by
    simp only [scaleTriple_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, scaleTriple_one])

/-- For a rotation of order dividing three, the size of the set is congruent to the
number of fixed points of the rotation. -/
private theorem card_mod_three_fixed {α : Type*} [Finite α] (e : Equiv.Perm α)
    (he : e ^ 3 = 1) :
    Nat.card α ≡ Nat.card {x : α // e x = x} [MOD 3] := by
  let G := Subgroup.zpowers e
  have hG : IsPGroup 3 G := IsPGroup.of_card_dvd_pow (n := 1)
    (by simpa [G, Nat.card_zpowers] using orderOf_dvd_of_pow_eq_one he)
  refine (hG.card_modEq_card_fixedPoints α).trans ?_
  apply congrArg (· % 3)
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  change (∀ g : G, g • x = x) ↔ e x = x
  constructor
  · intro hx
    simpa [Subgroup.smul_def, Equiv.Perm.smul_def] using hx ⟨e, Subgroup.mem_zpowers e⟩
  · intro hx g
    exact smul_eq_self_of_mem_zpowers g.2 (by simpa [Equiv.Perm.smul_def] using hx)

private theorem scale_fixed_iff {F : Type*} [Field F] (w : F) (hw : w ≠ 1)
    (x : F × F × F) : scaleTriple w x = x ↔ x = 0 := by
  have coord (y : F) (hy : w * y = y) : y = 0 := by
    apply (mul_eq_zero.mp (show (w - 1) * y = 0 by rw [sub_mul, hy, one_mul, sub_self])).resolve_left
    exact sub_ne_zero.mpr hw
  constructor
  · intro h
    exact Prod.ext (coord _ (congrArg Prod.fst h)) (Prod.ext
      (coord _ (congrArg (fun v => v.2.1) h)) (coord _ (congrArg (fun v => v.2.2) h)))
  · rintro rfl
    simp [scaleTriple]

/-- Cubic homogeneity gives a free three-cycle on every nonzero point of a fiber. -/
private theorem card_cubic_fiber_mod_three {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (a b c t : F) (w : Fˣ) (hw : w ^ 3 = 1) (hw1 : w ≠ 1) :
    Nat.card {x : F × F × F // a * x.1 ^ 3 + b * x.2.1 ^ 3 + c * x.2.2 ^ 3 = t}
      ≡ (if t = 0 then 1 else 0) [MOD 3] := by
  classical
  let f : F × F × F → F := fun x => a * x.1 ^ 3 + b * x.2.1 ^ 3 + c * x.2.2 ^ 3
  have hroot : (w : F) ^ 3 = 1 := by simpa only [Units.val_pow_eq_pow_val, Units.val_one] using congrArg Units.val hw
  have hwne : (w : F) ≠ 1 := fun he => hw1 (Units.ext he)
  have hf : ∀ x, f (scaleTriple (w : F) x) = f x := by
    intro x
    simp [f, scaleTriple, mul_pow, hroot]
  let e := fiberScale f t w hf
  have hCube : e ^ 3 = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    change scaleTriple (w : F) (scaleTriple (w : F) (scaleTriple (w : F) x.1)) = x.1
    rw [scaleTriple_mul, scaleTriple_mul, ← pow_two, ← pow_succ, hroot, scaleTriple_one]
  have eFixed (x : {x // f x = t}) : e x = x ↔ x.1 = 0 :=
    Subtype.ext_iff.trans (scale_fixed_iff _ hwne x.1)
  change Nat.card {x // f x = t} ≡ _ [MOD 3]
  refine (card_mod_three_fixed e hCube).trans (congrArg (· % 3) ?_)
  let fixed : {x : {x // f x = t} // e x = x} ≃ {x : {x // f x = t} // x.1 = 0} :=
    Equiv.subtypeEquivRight eFixed
  rw [Nat.card_congr fixed]
  have hzero : f 0 = 0 := by simp [f]
  by_cases ht : t = 0
  · let x0 : {x // f x = t} := ⟨0, hzero.trans ht.symm⟩
    let : Unique {x : {x // f x = t} // x.1 = 0} :=
      { default := ⟨x0, rfl⟩, uniq := fun x => Subtype.ext (Subtype.ext x.2) }
    simp [ht]
  · let : IsEmpty {x : {x // f x = t} // x.1 = 0} :=
      ⟨fun x => ht (x.1.2.symm.trans ((congrArg f x.2).trans hzero))⟩
    simp [ht]

private theorem exists_cubic_rotation {p : ℕ} [Fact p.Prime] (h : p % 3 = 1) :
    ∃ w : (ZMod p)ˣ, w ^ 3 = 1 ∧ w ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hcard : 3 ∣ Nat.card (ZMod p)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have := hp.pos
    omega
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' 3 hcard
  refine ⟨w, hw ▸ pow_orderOf_eq_one w, ?_⟩
  intro he
  simp [he] at hw

end CubicExponentialSum
namespace CubicExponentialSum

private theorem cubicTripleCount_mod_three {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 1) (a g t : ZMod p) :
    cubicTripleCount a g t ≡ (if t = 0 then 1 else 0) [MOD 3] := by
  obtain ⟨w, hw, hw1⟩ := exists_cubic_rotation hp
  rw [cubicTripleCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact card_cubic_fiber_mod_three a (a * g) (a * g ^ 2) t w hw hw1

/-- The local cubic wave has an absolute gap at every nonzero coefficient. -/
private theorem norm_wave_ge_quarter_of_mod_three_eq_one (p : ℕ) [Fact p.Prime]
    (hp : p % 3 = 1) {a : ZMod p} (ha : a ≠ 0) :
    (1 / 4 : ℝ) ≤ ‖wave p a‖ := by
  obtain ⟨g, hg⟩ := exists_cubic_wave_generator (p := p)
  have hzero : cubicTripleCount a ↑g 0 ≡ 1 [MOD 3] := by
    simpa using cubicTripleCount_mod_three hp a (g : ZMod p) 0
  have hone := cubicTripleCount_mod_three hp a (g : ZMod p) 1
  simp only [if_neg one_ne_zero] at hone
  have hcount : cubicTripleCount a ↑g 0 ≠ cubicTripleCount a ↑g 1 := by
    intro h
    rw [h] at hzero
    exact (by decide : ¬(1 ≡ 0 [MOD 3])) (hzero.symm.trans hone)
  have hψ : ∑ x : ZMod p, ZMod.stdAddChar x = 0 := by
    simpa using AddChar.sum_eq_zero_of_ne_one
      ((ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0))
  exact norm_prime_wave_ge_quarter_of_count_ne ZMod.stdAddChar hψ a g hg hcount
    (norm_wave_le_two_sqrt_of_mod_three_eq_one p hp (mul_ne_zero ha (Units.ne_zero g)))
    (norm_wave_le_two_sqrt_of_mod_three_eq_one p hp
      (mul_ne_zero ha (pow_ne_zero _ (Units.ne_zero g))))


end CubicExponentialSum

open scoped BigOperators

theorem solution (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) :
    (1 / 4 : ℝ) ≤ ‖∑ x : ZMod p, ZMod.stdAddChar (a * x ^ 3)‖ :=
  CubicExponentialSum.norm_wave_ge_quarter_of_mod_three_eq_one p hp ha
