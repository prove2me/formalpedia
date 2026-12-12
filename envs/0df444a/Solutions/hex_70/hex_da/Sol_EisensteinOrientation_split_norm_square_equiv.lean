-- Prove2me | solution 1 for EisensteinOrientation.split_norm_square_equiv
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:57:17.464482+00:00
-- url     : https://prove2.me/submissions/26e16683-55f3-4be4-8a8c-0b675dca3eb1

import Mathlib

set_option autoImplicit false
open scoped BigOperators

namespace RSACubicWave

open scoped BigOperators

/-- The complete cubic additive sum modulo a positive integer. -/
noncomputable def wave (n : ℕ) [NeZero n] (a : ZMod n) : ℂ :=
  ∑ x : ZMod n, ZMod.stdAddChar (a * x ^ 3)

/-- Cubing permutes the prime field if the prime is two modulo three. -/
theorem cube_bijective_of_mod_three_eq_two (p : ℕ) [Fact p.Prime]
    (hp : p % 3 = 2) : Function.Bijective (fun x : ZMod p => x ^ 3) := by
  have hinv (x : ZMod p) : x ^ (3 * (2 * (p / 3) + 1)) = x := by
    by_cases hx : x = 0
    · rw [hx, zero_pow (by positivity)]
    · have hexp : 3 * (2 * (p / 3) + 1) = (p - 1) * 2 + 1 := by omega
      rw [hexp, pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul, pow_one]
  have hleft : Function.LeftInverse (fun x : ZMod p => x ^ (2 * (p / 3) + 1))
      (fun x : ZMod p => x ^ 3) := by
    intro x
    change (x ^ 3) ^ (2 * (p / 3) + 1) = x
    rw [← pow_mul, hinv]
  have hright : Function.RightInverse (fun x : ZMod p => x ^ (2 * (p / 3) + 1))
      (fun x : ZMod p => x ^ 3) := by
    intro x
    change (x ^ (2 * (p / 3) + 1)) ^ 3 = x
    rw [← pow_mul, mul_comm _ 3, hinv]
  exact ⟨hleft.injective, hright.surjective⟩

/-- In the permutation case, a nonzero shift leaves the sum equal to zero. -/
theorem wave_eq_zero_of_mod_three_eq_two (p : ℕ) [Fact p.Prime]
    (hp : p % 3 = 2) {a : ZMod p} (ha : a ≠ 0) : wave p a = 0 := by
  let f : ZMod p → ZMod p := fun x => x ^ 3
  have hψ := (ZMod.isPrimitive_stdAddChar p) ha
  calc
    wave p a = ∑ y : ZMod p, ZMod.stdAddChar (a * y) := by
      exact Fintype.sum_bijective f (cube_bijective_of_mod_three_eq_two p hp) _ _ fun _ => rfl
    _ = 0 := AddChar.sum_eq_zero_of_ne_one hψ


/-- A cubic multiplicative character cuts out the subgroup of nonzero cubes. -/
theorem exists_cubic_character (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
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


theorem cubic_inv_eq_sq {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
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
theorem wave_eq_gauss (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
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
theorem gauss_norm_eq_sqrt (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1)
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

theorem gauss_norm_eq_sqrt_std (p : ℕ) [Fact p.Prime] {χ : MulChar (ZMod p) ℂ}
    (hχ : χ ≠ 1) : ‖gaussSum χ ZMod.stdAddChar‖ = Real.sqrt p := by
  simpa only [AddChar.mulShift_one] using gauss_norm_eq_sqrt p hχ (a := 1) one_ne_zero

/-- The two terms rotate by inverse cubic phases when the frequency is shifted. -/
theorem wave_eq_rotate_gauss (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ 3 = 1)
    (hker : ∀ x : ZMod p, x ≠ 0 → ((∃ y : ZMod p, y ^ 3 = x) ↔ χ x = 1))
    {a : ZMod p} (ha : a ≠ 0) :
    wave p a = (χ a)⁻¹ * gaussSum χ ZMod.stdAddChar +
      χ a * gaussSum χ⁻¹ ZMod.stdAddChar := by
  rw [wave_eq_gauss p hp χ hχ hker ha]
  let a' := Units.mk0 a ha
  have h1 := gaussSum_mulShift_eq χ ZMod.stdAddChar a'
  have h2 := gaussSum_mulShift_eq χ⁻¹ ZMod.stdAddChar a'
  simpa [a', MulChar.inv_apply_eq_inv'] using congrArg₂ (· + ·) h1 h2

theorem cubic_char_neg_one_eq_one {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ^ 3 = 1) : χ (-1) = 1 := by
  have h2 : χ (-1) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  have h3 : χ (-1) ^ 3 = 1 := by
    rw [← MulChar.pow_apply' χ (by decide), hχ, MulChar.one_apply]
    exact isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr one_ne_zero)
  change χ (-1) ^ (2 + 1 : ℕ) = 1 at h3
  rwa [pow_succ, h2, one_mul] at h3

theorem cubic_gauss_inverse_eq_star {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ^ 3 = 1) {ψ : AddChar (ZMod p) ℂ} :
    gaussSum χ⁻¹ ψ = star (gaussSum χ ψ) := by
  have h := mul_gaussSum_inv_eq_gaussSum χ⁻¹ ψ
  simpa [star_gaussSum_eq, MulChar.inv_apply_eq_inv', cubic_char_neg_one_eq_one χ hχ] using h.symm

/-- The sum of the two cubic Gauss sums has magnitude at most twice the square root. -/
theorem norm_wave_le_two_sqrt_of_mod_three_eq_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    {a : ZMod p} (ha : a ≠ 0) : ‖wave p a‖ ≤ 2 * Real.sqrt p := by
  obtain ⟨χ, hχne, hχthree, hker⟩ := exists_cubic_character p hp
  have hχine : χ⁻¹ ≠ 1 := by simpa using hχne
  rw [wave_eq_gauss p hp χ hχthree hker ha]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [gauss_norm_eq_sqrt p hχne ha, gauss_norm_eq_sqrt p hχine ha, two_mul]

end RSACubicWave

open scoped BigOperators
open Finset

namespace RSACubicWave

abbrev CubicTriple (p : ℕ) := ZMod p × ZMod p × ZMod p

def cubicTripleValue {p : ℕ} (a g : ZMod p) (x : CubicTriple p) : ZMod p :=
  a * x.1 ^ 3 + (a * g) * x.2.1 ^ 3 + (a * g ^ 2) * x.2.2 ^ 3

def cubicTripleCount {p : ℕ} [NeZero p] (a g t : ZMod p) : ℕ :=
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

theorem cubicTripleCount_of_ne_zero (a : ZMod p) (g : (ZMod p)ˣ)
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

theorem sum_cubicTripleCount (a g : ZMod p) :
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

theorem cyclic_product_eq_count_sub (ψ : AddChar (ZMod p) ℂ)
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

theorem dvd_cubicTripleCount_sub (a : ZMod p) (g : (ZMod p)ˣ)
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

end Prime
end RSACubicWave

namespace RSACubicWave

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
theorem card_mod_three_fixed {α : Type*} [Finite α] (e : Equiv.Perm α)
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
theorem card_cubic_fiber_mod_three {F : Type*} [Field F] [Finite F] [DecidableEq F]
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

theorem exists_cubic_rotation {p : ℕ} [Fact p.Prime] (h : p % 3 = 1) :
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

end RSACubicWave

namespace RSACubicWave

private theorem cubic_character_value_cube {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ^ 3 = 1) {a : ZMod p} (ha : a ≠ 0) : χ a ^ 3 = 1 := by
  rw [← MulChar.pow_apply' χ (by decide), hχ, MulChar.one_apply]
  exact isUnit_iff_ne_zero.mpr ha

private theorem three_phase_moments {z A B : ℂ} (hz3 : z ^ 3 = 1) (hz1 : z ≠ 1) :
    let w₀ := A + B
    let w₁ := z ^ 2 * A + z * B
    let w₂ := z * A + z ^ 2 * B
    w₀ + w₁ + w₂ = 0 ∧ w₀ ^ 2 + w₁ ^ 2 + w₂ ^ 2 = 6 * A * B := by
  have hzero : (z - 1) * (1 + z ^ 2 + z) = 0 := by linear_combination hz3
  have hsum := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hz1)
  have hz4 : z ^ 4 = z := by
    change z ^ (3 + 1 : ℕ) = z
    rw [pow_succ, hz3, one_mul]
  dsimp
  constructor
  · calc
      _ = (1 + z ^ 2 + z) * (A + B) := by ring
      _ = _ := by rw [hsum, zero_mul]
  · calc
      _ = (1 + z ^ 2 + z ^ 4) * (A ^ 2 + B ^ 2) + 2 * (1 + 2 * z ^ 3) * A * B := by
        ring
      _ = _ := by rw [hz4, hsum, hz3, zero_mul, zero_add]; ring

/-- For a prime congruent to one modulo three, the three cubic coset sums have
sum zero and square sum six times the prime. -/
theorem wave_coset_moments (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    wave p a + wave p (a * g) + wave p (a * (g : ZMod p) ^ 2) = 0 ∧
    wave p a ^ 2 + wave p (a * g) ^ 2 + wave p (a * (g : ZMod p) ^ 2) ^ 2 = 6 * p := by
  obtain ⟨χ, hχne, hχ3, hker⟩ := exists_cubic_character p hp
  let z := χ (g : ZMod p)
  have hz3 : z ^ 3 = 1 := cubic_character_value_cube χ hχ3 g.ne_zero
  have hz1 : z ≠ 1 := by
    intro hz
    apply hχne
    have hg' (u : (ZMod p)ˣ) : u ∈ Subgroup.zpowers g :=
      mem_powers_iff_mem_zpowers.mp (hg u)
    apply (MulChar.eq_iff hg' _ _).mpr
    exact hz.trans (MulChar.one_apply_coe g).symm
  have hzinv : z⁻¹ = z ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_succ'] using hz3
  have hz4 : z ^ 4 = z := by
    change z ^ (3 + 1 : ℕ) = z
    rw [pow_succ, hz3, one_mul]
  let G := gaussSum χ ZMod.stdAddChar
  let H := gaussSum χ⁻¹ ZMod.stdAddChar
  let u := χ a
  let A := u⁻¹ * G
  let B := u * H
  have hu0 : u ≠ 0 := by
    have hu3 : u ^ 3 = 1 := cubic_character_value_cube χ hχ3 ha
    intro hu
    simp [hu] at hu3
  have hGH : G * H = (p : ℂ) := by
    change G * gaussSum χ⁻¹ ZMod.stdAddChar = _
    rw [cubic_gauss_inverse_eq_star χ hχ3]
    change G * (starRingEnd ℂ) G = _
    rw [Complex.mul_conj, ← Complex.sq_norm, gauss_norm_eq_sqrt_std p hχne,
      Real.sq_sqrt (Nat.cast_nonneg p)]
    norm_cast
  have hAB : A * B = (p : ℂ) := by
    dsimp only [A, B]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hu0, one_mul, hGH]
  have h0 : wave p a = A + B := wave_eq_rotate_gauss p hp χ hχ3 hker ha
  have h1 : wave p (a * g) = z ^ 2 * A + z * B := by
    rw [wave_eq_rotate_gauss p hp χ hχ3 hker (mul_ne_zero ha g.ne_zero), map_mul]
    change (u * z)⁻¹ * G + (u * z) * H = _
    rw [mul_inv_rev, hzinv]
    dsimp only [A, B]
    ring
  have h2 : wave p (a * (g : ZMod p) ^ 2) = z * A + z ^ 2 * B := by
    rw [wave_eq_rotate_gauss p hp χ hχ3 hker (mul_ne_zero ha (pow_ne_zero _ g.ne_zero)),
      map_mul, map_pow]
    change (u * z ^ 2)⁻¹ * G + (u * z ^ 2) * H = _
    rw [mul_inv_rev, ← inv_pow, hzinv, ← pow_mul, hz4]
    dsimp only [A, B]
    ring
  rw [h0, h1, h2]
  obtain ⟨hzsum, hsqsum⟩ := @three_phase_moments z A B hz3 hz1
  refine ⟨hzsum, hsqsum.trans ?_⟩
  rw [mul_assoc, hAB]

/-- Each prime-local cubic sum is real. -/
theorem wave_im_eq_zero_of_mod_three_eq_one (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) : (wave p a).im = 0 := by
  obtain ⟨χ, _, hχ3, hker⟩ := exists_cubic_character p hp
  have hunit := Complex.norm_eq_one_of_pow_eq_one (cubic_character_value_cube χ hχ3 ha)
    (by decide)
  rw [wave_eq_rotate_gauss p hp χ hχ3 hker ha, cubic_gauss_inverse_eq_star χ hχ3,
    Complex.inv_eq_conj hunit]
  simp only [Complex.star_def, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Real form of the prime-local sum, second moment, and individual bound. -/
theorem wave_coset_real_moments (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    let c₀ := (wave p a).re
    let c₁ := (wave p (a * g)).re
    let c₂ := (wave p (a * (g : ZMod p) ^ 2)).re
    c₀ + c₁ + c₂ = 0 ∧ c₀ ^ 2 + c₁ ^ 2 + c₂ ^ 2 = 6 * p ∧
      |c₀| ≤ 2 * Real.sqrt p ∧ |c₁| ≤ 2 * Real.sqrt p ∧ |c₂| ≤ 2 * Real.sqrt p := by
  have ha₁ := mul_ne_zero ha g.ne_zero
  have ha₂ := mul_ne_zero ha (pow_ne_zero 2 g.ne_zero)
  obtain ⟨hsum, hsqsum⟩ := wave_coset_moments p hp a ha g hg
  have hbound (b : ZMod p) (hb : b ≠ 0) : |(wave p b).re| ≤ 2 * Real.sqrt p :=
    (Complex.abs_re_le_norm _).trans (norm_wave_le_two_sqrt_of_mod_three_eq_one p hp hb)
  refine ⟨?_, ?_, hbound _ ha, hbound _ ha₁, hbound _ ha₂⟩
  · simpa using congrArg Complex.re hsum
  · have hre (b : ZMod p) (hb : b ≠ 0) : (wave p b ^ 2).re = (wave p b).re ^ 2 := by
      simp [pow_two, Complex.mul_re, wave_im_eq_zero_of_mod_three_eq_one p hp b hb]
    simpa [Complex.add_re, hre _ ha, hre _ ha₁, hre _ ha₂, Complex.mul_re] using
      congrArg Complex.re hsqsum

end RSACubicWave

namespace RSACubicWave

open scoped BigOperators

private theorem period_fiber_count_mod_three {p : ℕ} [Fact p.Prime]
    (hp : p % 3 = 1) (a g t : ZMod p) :
    cubicTripleCount a g t ≡ (if t = 0 then 1 else 0) [MOD 3] := by
  obtain ⟨w, hw, hw1⟩ := exists_cubic_rotation hp
  rw [cubicTripleCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact card_cubic_fiber_mod_three a (a * g) (a * g ^ 2) t w hw hw1

/-- The cubic period polynomial is (X^3-3pX-pA) for an integer (Aequiv1mod 3). -/
theorem wave_coset_polynomial (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    ∃ A : ℤ, A % 3 = 1 ∧ ∀ X : ℂ,
      (X - wave p a) * (X - wave p (a * g)) * (X - wave p (a * (g : ZMod p) ^ 2)) =
        X ^ 3 - 3 * (p : ℂ) * X - (p : ℂ) * (A : ℂ) := by
  let u := wave p a
  let v := wave p (a * g)
  let w := wave p (a * (g : ZMod p) ^ 2)
  have hψ : ∑ t : ZMod p, ZMod.stdAddChar t = 0 := by
    simpa using AddChar.sum_eq_zero_of_ne_one
      ((ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0))
  have hprod : u * v * w =
      ((cubicTripleCount a ↑g 0 : ℤ) - cubicTripleCount a ↑g 1 : ℤ) :=
    cyclic_product_eq_count_sub ZMod.stdAddChar hψ a g hg
  obtain ⟨A, hA⟩ := dvd_cubicTripleCount_sub a g hg
  have h0 : cubicTripleCount a ↑g 0 % 3 = 1 := by
    simpa [Nat.ModEq] using period_fiber_count_mod_three hp a (g : ZMod p) 0
  have h1 : cubicTripleCount a ↑g 1 % 3 = 0 := by
    simpa [Nat.ModEq] using period_fiber_count_mod_three hp a (g : ZMod p) 1
  have hP : (p : ℤ) % 3 = 1 := by omega
  have hmod : ((p : ℤ) * A) % 3 = 1 := by
    rw [← hA]
    omega
  have hAmod : A % 3 = 1 := by
    simpa only [Int.mul_emod, hP, one_mul, Int.emod_emod] using hmod
  refine ⟨A, hAmod, ?_⟩
  intro X
  change (X - u) * (X - v) * (X - w) = _
  have hprod' : u * v * w = (p : ℂ) * (A : ℂ) := by
    rw [hprod, hA, Int.cast_mul, Int.cast_natCast]
  obtain ⟨hsum, hsumSq⟩ := wave_coset_moments p hp a ha g hg
  change u + v + w = 0 at hsum
  change u ^ 2 + v ^ 2 + w ^ 2 = 6 * (p : ℂ) at hsumSq
  have hcross : u * v + u * w + v * w = -3 * (p : ℂ) := by
    have hsq : (u + v + w) ^ 2 = 0 := by rw [hsum, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    linear_combination hsq / 2 - hsumSq / 2
  calc
    _ = X ^ 3 - (u + v + w) * X ^ 2 + (u * v + u * w + v * w) * X - u * v * w := by
      ring
    _ = _ := by rw [hsum, hcross, zero_mul, sub_zero, hprod']; ring


end RSACubicWave

namespace RSACubicWave

open scoped BigOperators

private noncomputable def cubicUnity : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

private theorem cubicUnity_primitive : IsPrimitiveRoot cubicUnity 3 := by
  simpa [cubicUnity] using Complex.isPrimitiveRoot_exp 3 (by decide)

private theorem cubicUnity_sq : cubicUnity ^ 2 = -cubicUnity - 1 := by
  have hcube := cubicUnity_primitive.pow_eq_one
  have hne : cubicUnity ≠ 1 := cubicUnity_primitive.ne_one (by decide)
  have h : (cubicUnity - 1) * (cubicUnity ^ 2 + cubicUnity + 1) = 0 := by
    linear_combination hcube
  have ht := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  linear_combination ht

private theorem cubicUnity_conj : (starRingEnd ℂ) cubicUnity = -cubicUnity - 1 := by
  have hn := Complex.norm_eq_one_of_pow_eq_one cubicUnity_primitive.pow_eq_one (by decide)
  have hInv : cubicUnity⁻¹ = cubicUnity ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    simpa only [pow_succ'] using cubicUnity_primitive.pow_eq_one
  change (starRingEnd ℂ) cubicUnity = _
  rw [← Complex.inv_eq_conj hn, hInv, cubicUnity_sq]

private theorem cubic_adjoin_coordinates {v : ℂ}
    (hv : v ∈ Algebra.adjoin ℤ ({cubicUnity} : Set ℂ)) :
    ∃ a b : ℤ, v = (a : ℂ) + (b : ℂ) * cubicUnity := by
  induction hv using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨0, 1, by simp⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a + c, b + d, ?_⟩
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
    push_cast
    linear_combination (b : ℂ) * d * cubicUnity_sq

private theorem cubic_jacobi_coordinates {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ 3 = 1) :
    ∃ a b : ℤ, jacobiSum χ χ = (a : ℂ) + 3 * (b : ℂ) * cubicUnity := by
  have hdiv : 3 ∣ Fintype.card (ZMod p) - 1 := by
    rw [ZMod.card]
    have hp0 := (Fact.out : p.Prime).pos
    omega
  obtain ⟨v, hv, hJ⟩ :=
    exists_jacobiSum_eq_neg_one_add (by decide : 2 < 3) hχ hχ hdiv cubicUnity_primitive
  obtain ⟨a, b, hz⟩ := cubic_adjoin_coordinates hv
  refine ⟨-1 + 3 * b, b - a, ?_⟩
  have hdiff : (cubicUnity - 1) ^ 2 = -3 * cubicUnity := by
    linear_combination cubicUnity_sq
  rw [hJ, hz, hdiff]
  push_cast
  linear_combination (-3 * (b : ℂ)) * cubicUnity_sq

private theorem cubic_gauss_cubes {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ^ 3 = 1) (hχne : χ ≠ 1) :
    let G := gaussSum χ ZMod.stdAddChar
    let H := gaussSum χ⁻¹ ZMod.stdAddChar
    let J := jacobiSum χ χ
    G * H = (p : ℂ) ∧ G ^ 3 = (p : ℂ) * J ∧
      H ^ 3 = (p : ℂ) * (starRingEnd ℂ) J := by
  dsimp only
  let G := gaussSum χ ZMod.stdAddChar
  let H := gaussSum χ⁻¹ ZMod.stdAddChar
  have hGH : G * H = (p : ℂ) := by
    change G * gaussSum χ⁻¹ ZMod.stdAddChar = _
    rw [cubic_gauss_inverse_eq_star χ hχ]
    change G * (starRingEnd ℂ) G = _
    rw [Complex.mul_conj, ← Complex.sq_norm, gauss_norm_eq_sqrt_std p hχne,
      Real.sq_sqrt (Nat.cast_nonneg p)]
    norm_cast
  have hχsq : χ * χ = χ⁻¹ := (pow_two χ).symm.trans (cubic_inv_eq_sq χ hχ).symm
  have hχsqne : χ * χ ≠ 1 := by rw [hχsq]; simpa using hχne
  have hJ := jacobiSum_mul_nontrivial hχsqne (ZMod.stdAddChar : AddChar (ZMod p) ℂ)
  rw [hχsq] at hJ
  change H * jacobiSum χ χ = G * G at hJ
  have hG : G ^ 3 = (p : ℂ) * jacobiSum χ χ := by
    linear_combination -G * hJ + jacobiSum χ χ * hGH
  have hH : H ^ 3 = (p : ℂ) * (starRingEnd ℂ) (jacobiSum χ χ) := by
    have hc := congrArg (starRingEnd ℂ) hG
    change gaussSum χ⁻¹ ZMod.stdAddChar ^ 3 = _
    rw [cubic_gauss_inverse_eq_star χ hχ]
    change (starRingEnd ℂ) G ^ 3 = _
    simpa only [map_pow, map_mul, map_natCast] using hc
  exact ⟨hGH, hG, hH⟩

private theorem cubic_jacobi_norm {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℂ)
    (hχ : χ ^ 3 = 1) (hχne : χ ≠ 1) :
    jacobiSum χ χ * (starRingEnd ℂ) (jacobiSum χ χ) = (p : ℂ) := by
  obtain ⟨hGH, hG, hH⟩ := cubic_gauss_cubes χ hχ hχne
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  calc
    _ = ((p : ℂ) * jacobiSum χ χ) * ((p : ℂ) * (starRingEnd ℂ) (jacobiSum χ χ)) := by ring
    _ = ((gaussSum χ ZMod.stdAddChar) * (gaussSum χ⁻¹ ZMod.stdAddChar)) ^ 3 := by
      rw [mul_pow, hG, hH]
    _ = _ := by rw [hGH]; ring

private theorem cubic_jacobi_trace_and_norm {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ 3 = 1) (hχne : χ ≠ 1) :
    ∃ A B : ℤ, 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧
      jacobiSum χ χ + (starRingEnd ℂ) (jacobiSum χ χ) = (A : ℂ) := by
  obtain ⟨a, b, h⟩ := cubic_jacobi_coordinates hp χ hχ
  have hc : (starRingEnd ℂ) (jacobiSum χ χ) =
      (a : ℂ) + 3 * (b : ℂ) * (-cubicUnity - 1) := by
    rw [h, map_add, map_mul, map_mul, map_intCast, map_intCast, map_ofNat,
      cubicUnity_conj]
  refine ⟨2 * a - 3 * b, b, ?_, ?_⟩
  · have hnorm := cubic_jacobi_norm χ hχ hχne
    rw [hc, h] at hnorm
    have hcast : (4 : ℂ) * (p : ℂ) =
        (2 * (a : ℂ) - 3 * (b : ℂ)) ^ 2 + 27 * (b : ℂ) ^ 2 := by
      linear_combination -4 * hnorm - 36 * (b : ℂ)^2 * cubicUnity_sq
    exact_mod_cast hcast
  · rw [hc, h]
    push_cast
    ring

/-- A rational prime congruent to one modulo three is an Eisenstein norm. -/
theorem split_prime_eisenstein_representation (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 - a * b + b ^ 2 := by
  obtain ⟨χ, hχne, hχ, _⟩ := exists_cubic_character p hp
  obtain ⟨a, b, hj⟩ := cubic_jacobi_coordinates hp χ hχ
  have hc : (starRingEnd ℂ) (jacobiSum χ χ) =
      (a : ℂ) + 3 * (b : ℂ) * (-cubicUnity - 1) := by
    rw [hj, map_add, map_mul, map_mul, map_intCast, map_intCast, map_ofNat,
      cubicUnity_conj]
  have hn := cubic_jacobi_norm χ hχ hχne
  rw [hc, hj] at hn
  refine ⟨a, 3 * b, ?_⟩
  have hcast : (p : ℂ) = (a : ℂ) ^ 2 - (a : ℂ) * (3 * (b : ℂ)) +
      (3 * (b : ℂ)) ^ 2 := by
    linear_combination -hn - 9 * (b : ℂ) ^ 2 * cubicUnity_sq
  exact_mod_cast hcast

private theorem cubic_wave_cube_trace (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ^ 3 = 1) (hχne : χ ≠ 1)
    (hker : ∀ x : ZMod p, x ≠ 0 → ((∃ y : ZMod p, y ^ 3 = x) ↔ χ x = 1))
    (a : ZMod p) (ha : a ≠ 0) :
    wave p a ^ 3 - 3 * (p : ℂ) * wave p a =
      (p : ℂ) * (jacobiSum χ χ + (starRingEnd ℂ) (jacobiSum χ χ)) := by
  obtain ⟨hGH, hG, hH⟩ := cubic_gauss_cubes χ hχ hχne
  have hu3 : χ a ^ 3 = 1 := by
    rw [← MulChar.pow_apply' χ (by decide), hχ,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr ha)]
  have hu0 : χ a ≠ 0 := by intro hu; simp [hu] at hu3
  let U := (χ a)⁻¹ * gaussSum χ ZMod.stdAddChar
  let V := χ a * gaussSum χ⁻¹ ZMod.stdAddChar
  have hUV : U * V = (p : ℂ) := by
    dsimp only [U, V]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hu0, one_mul, hGH]
  have hU : U ^ 3 = (p : ℂ) * jacobiSum χ χ := by
    dsimp only [U]
    rw [mul_pow, inv_pow, hu3, inv_one, one_mul, hG]
  have hV : V ^ 3 = (p : ℂ) * (starRingEnd ℂ) (jacobiSum χ χ) := by
    dsimp only [V]
    rw [mul_pow, hu3, one_mul, hH]
  rw [wave_eq_rotate_gauss p hp χ hχ hker ha]
  change (U + V) ^ 3 - 3 * (p : ℂ) * (U + V) = _
  calc
    _ = U ^ 3 + V ^ 3 := by linear_combination 3 * (U + V) * hUV
    _ = _ := by rw [hU, hV, mul_add]

/-- The classical cubic period polynomial and its Eisenstein parameters. -/
theorem wave_coset_polynomial_eisenstein (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (a : ZMod p) (ha : a ≠ 0) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    ∃ A B : ℤ, A % 3 = 1 ∧ 4 * (p : ℤ) = A ^ 2 + 27 * B ^ 2 ∧
      ∀ X : ℂ,
        (X - wave p a) * (X - wave p (a * g)) * (X - wave p (a * (g : ZMod p) ^ 2)) =
          X ^ 3 - 3 * (p : ℂ) * X - (p : ℂ) * (A : ℂ) := by
  obtain ⟨χ, hχne, hχ, hker⟩ := exists_cubic_character p hp
  obtain ⟨A, B, hnorm, htrace⟩ := cubic_jacobi_trace_and_norm hp χ hχ hχne
  have h := cubic_wave_cube_trace p hp χ hχ hχne hker a ha
  rw [htrace] at h
  obtain ⟨L, hL, hpol⟩ := wave_coset_polynomial p hp a ha g hg
  have hc := hpol (wave p a)
  simp only [sub_self, zero_mul] at hc
  have heq : (p : ℂ) * (L : ℂ) = (p : ℂ) * (A : ℂ) := by
    linear_combination hc + h
  have hpne : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hLA : L = A := by exact_mod_cast mul_left_cancel₀ hpne heq
  subst A
  exact ⟨L, B, hL, hnorm, hpol⟩


end RSACubicWave


namespace RSACubicWave

theorem jacobi_neg_three_eq_at_three {n : ℕ} (hn : Odd n) :
    jacobiSym (-3) n = jacobiSym (n : ℤ) 3 := by
  have h3 : Odd (3 : ℕ) := by decide
  have hrec : jacobiSym 3 n = (-1) ^ (n / 2) * jacobiSym (n : ℤ) 3 := by
    simpa using jacobiSym.quadratic_reciprocity h3 hn
  rw [jacobiSym.neg (3 : ℤ) hn, hrec, ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp hn),
    ← mul_assoc, ← mul_pow]
  norm_num

private theorem jacobi_at_three_eq_one_iff (n : ℕ) :
    jacobiSym (n : ℤ) 3 = 1 ↔ n % 3 = 1 := by
  have hz : jacobiSym (0 : ℤ) 3 = 0 := jacobiSym.zero_left (by decide)
  have ho : jacobiSym (1 : ℤ) 3 = 1 := jacobiSym.one_left 3
  have ht : jacobiSym (2 : ℤ) 3 = -1 := by
    rw [jacobiSym.at_two (show Odd (3 : ℕ) by decide)]
    decide
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [jacobiSym.mod_left]
  change jacobiSym ((n : ℤ) % 3) 3 = 1 ↔ n % 3 = 1
  rcases hmod with h | h | h
  · have h' : (n : ℤ) % 3 = 0 := by omega
    rw [h', hz, h]
    decide
  · have h' : (n : ℤ) % 3 = 1 := by omega
    rw [h', ho, h]
    decide
  · have h' : (n : ℤ) % 3 = 2 := by omega
    rw [h', ht, h]
    decide

theorem jacobi_neg_three_eq_one_iff {n : ℕ} (hn : Odd n) :
    jacobiSym (-3) n = 1 ↔ n % 3 = 1 := by
  rw [jacobi_neg_three_eq_at_three hn]
  exact jacobi_at_three_eq_one_iff n

theorem prime_square_neg_three_iff {p : ℕ} [Fact p.Prime] (hodd : Odd p) (h3 : p ≠ 3) :
    IsSquare (-3 : ZMod p) ↔ p % 3 = 1 := by
  have hz : ((-3 : ℤ) : ZMod p) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod p) = 0 := by
      simpa only [Int.cast_neg, Int.cast_ofNat, neg_eq_zero, Nat.cast_ofNat] using h
    rcases (Nat.dvd_prime Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h') with h | h
    · exact (Fact.out : p.Prime).ne_one h
    · exact h3 h
  have hleg := (legendreSym.eq_one_iff p hz).symm
  rw [jacobiSym.legendreSym.to_jacobiSym, jacobi_neg_three_eq_one_iff hodd] at hleg
  simpa only [Int.cast_neg, Int.cast_ofNat] using hleg

theorem semiprime_square_neg_three_iff {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hc : p.Coprime q) (hp : Odd p) (hq : Odd q) (hN : (p * q) % 3 = 1) :
    IsSquare (-3 : ZMod (p * q)) ↔ p % 3 = 1 ∧ q % 3 = 1 := by
  have hp3 : p ≠ 3 := by
    intro h
    subst p
    simp at hN
  have hq3 : q ≠ 3 := by
    intro h
    subst q
    simp at hN
  let e := ZMod.chineseRemainder hc
  constructor
  · intro h
    have hprod : IsSquare (-3 : ZMod p × ZMod q) := by
      simpa only [map_neg, map_ofNat] using h.map e
    have hP : IsSquare (-3 : ZMod p) := by simpa using hprod.map (RingHom.fst (ZMod p) (ZMod q))
    have hQ : IsSquare (-3 : ZMod q) := by simpa using hprod.map (RingHom.snd (ZMod p) (ZMod q))
    exact ⟨(prime_square_neg_three_iff hp hp3).mp hP, (prime_square_neg_three_iff hq hq3).mp hQ⟩
  · rintro ⟨hP, hQ⟩
    obtain ⟨u, hu⟩ := (prime_square_neg_three_iff hp hp3).mpr hP
    obtain ⟨v, hv⟩ := (prime_square_neg_three_iff hq hq3).mpr hQ
    have hs : IsSquare (-3 : ZMod p × ZMod q) := ⟨(u, v), Prod.ext hu hv⟩
    simpa only [map_neg, map_ofNat] using hs.map e.symm

theorem residue_controls :
    91 % 144 = 91 ∧ 235 % 144 = 91 ∧ jacobiSym (-3) 91 = 1 ∧ jacobiSym (-3) 235 = 1 ∧
      IsSquare (-3 : ZMod 91) ∧ ¬ IsSquare (-3 : ZMod 235) := by
  have h91J : jacobiSym (-3) 91 = 1 := (jacobi_neg_three_eq_one_iff (by decide)).mpr (by decide)
  have h235J : jacobiSym (-3) 235 = 1 := (jacobi_neg_three_eq_one_iff (by decide)).mpr (by decide)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have : Fact (Nat.Prime 47) := ⟨by decide⟩
  have h91 : IsSquare (-3 : ZMod 91) :=
    (semiprime_square_neg_three_iff (p := 7) (q := 13) (by decide) (by decide) (by decide)
      (by decide)).mpr (by decide)
  have h235 : ¬ IsSquare (-3 : ZMod 235) := by
    rw [show 235 = 5 * 47 by decide,
      semiprime_square_neg_three_iff (by decide) (by decide) (by decide) (by decide)]
    decide
  exact ⟨by decide, by decide, h91J, h235J, h91, h235⟩

end RSACubicWave


namespace EisensteinOrientation

/-- Every rational prime divisor lies in the split class modulo three. -/
def AllSplit (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 1

/-- An integral representation by the norm on the Eisenstein integers. -/
def HasNorm (n : ℕ) : Prop := ∃ a b : ℤ, (n : ℤ) = a ^ 2 - a * b + b ^ 2

theorem HasNorm.mul {m n : ℕ} (hm : HasNorm m) (hn : HasNorm n) :
    HasNorm (m * n) := by
  obtain ⟨a, b, ha⟩ := hm
  obtain ⟨c, d, hc⟩ := hn
  refine ⟨a * c - b * d, a * d + b * c - b * d, ?_⟩
  rw [Nat.cast_mul, ha, hc]
  ring

/-- Split prime divisors give a norm representation by multiplicativity. -/
theorem hasNorm_of_allSplit {n : ℕ} (hn : n ≠ 0) (h : AllSplit n) :
    HasNorm n := by
  induction n using induction_on_primes with
  | zero => exact (hn rfl).elim
  | one => exact ⟨1, 0, by norm_num⟩
  | prime_mul p m hp ih =>
    let : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ p * m := dvd_mul_right _ _
    have hpm := RSACubicWave.split_prime_eisenstein_representation p (h p hp hd)
    have hm : m ∣ p * m := dvd_mul_left _ _
    have hm0 : m ≠ 0 := (mul_ne_zero_iff.mp hn).2
    exact HasNorm.mul hpm (ih hm0 (fun q hq hqd => h q hq (hqd.trans hm)))

private theorem square_neg_three_of_mul {m n : ℕ} (hc : m.Coprime n)
    (hm : IsSquare (-3 : ZMod m)) (hn : IsSquare (-3 : ZMod n)) :
    IsSquare (-3 : ZMod (m * n)) := by
  let e := ZMod.chineseRemainder hc
  obtain ⟨u, hu⟩ := hm
  obtain ⟨v, hv⟩ := hn
  have hs : IsSquare (-3 : ZMod m × ZMod n) := ⟨(u, v), Prod.ext hu hv⟩
  simpa only [map_neg, map_ofNat] using hs.map e.symm

/-- At an odd squarefree modulus prime to three, split prime divisors give a
square root of minus three by the Chinese remainder theorem. -/
theorem square_neg_three_of_allSplit {n : ℕ}
    (hs : Squarefree n) (hn : Odd n) (h3 : ¬3 ∣ n) (hall : AllSplit n) :
    IsSquare (-3 : ZMod n) := by
  induction n using induction_on_primes with
  | zero => exact (hs.ne_zero rfl).elim
  | one => exact ⟨0, Subsingleton.elim _ _⟩
  | prime_mul p m hp ih =>
    let : Fact p.Prime := ⟨hp⟩
    have hd : p ∣ p * m := dvd_mul_right _ _
    have hm : m ∣ p * m := dvd_mul_left _ _
    have hp3 : p ≠ 3 := by intro he; exact h3 (he ▸ hd)
    obtain ⟨hcop, _, hms⟩ := Nat.squarefree_mul_iff.mp hs
    have hps := (RSACubicWave.prime_square_neg_three_iff (hn.of_dvd_nat hd) hp3).2 (hall p hp hd)
    exact square_neg_three_of_mul hcop hps
      (ih hms (hn.of_dvd_nat hm) (fun hd3 => h3 (hd3.trans hm))
        (fun q hq hqd => hall q hq (hqd.trans hm)))

/-- A square root of minus three reduces to one in every prime divisor. -/
theorem allSplit_of_square_neg_three {n : ℕ} (hn : Odd n) (h3 : ¬3 ∣ n)
    (hs : IsSquare (-3 : ZMod n)) : AllSplit n := by
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := by intro he; exact h3 (he ▸ hd)
  have hps : IsSquare (-3 : ZMod p) := by
    simpa only [map_neg, map_ofNat] using hs.map (ZMod.castHom hd (ZMod p))
  exact (RSACubicWave.prime_square_neg_three_iff (hn.of_dvd_nat hd) hp3).1 hps

/-- In an Eisenstein norm representation of a squarefree integer, the second
coordinate does not vanish modulo any prime divisor of the norm. -/
theorem norm_second_coordinate_ne_zero {n p : ℕ} [Fact p.Prime]
    (hs : Squarefree n) (hp : p ∣ n)
    {a b : ℤ} (h : (n : ℤ) = a ^ 2 - a * b + b ^ 2) :
    (b : ZMod p) ≠ 0 := by
  intro hb
  have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).2 hp
  have hab := congrArg (fun z : ℤ => (z : ZMod p)) h
  push_cast at hab
  rw [hn0, hb] at hab
  have ha : (a : ZMod p) = 0 := by simpa using hab.symm
  obtain ⟨a', ha'⟩ := (CharP.intCast_eq_zero_iff (ZMod p) p a).1 ha
  obtain ⟨b', hb'⟩ := (CharP.intCast_eq_zero_iff (ZMod p) p b).1 hb
  have hd : ((p : ℤ) * p) ∣ (n : ℤ) := by
    refine ⟨a' ^ 2 - a' * b' + b' ^ 2, ?_⟩
    rw [h, ha', hb']
    ring
  exact (Fact.out : p.Prime).not_isUnit (hs p (by exact_mod_cast hd))

/-- The second coordinate of a squarefree Eisenstein norm is a unit modulo
the norm. -/
theorem norm_second_coordinate_isUnit {n : ℕ} (hs : Squarefree n)
    {a b : ℤ} (h : (n : ℤ) = a ^ 2 - a * b + b ^ 2) :
    IsUnit (b : ZMod n) := by
  have hcop : b.natAbs.Coprime n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hG
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hG
    let : Fact p.Prime := ⟨hp⟩
    have hpN := hpd.trans (Nat.gcd_dvd_right b.natAbs n)
    have hpB : (p : ℤ) ∣ b := Int.natCast_dvd.2 (hpd.trans (Nat.gcd_dvd_left b.natAbs n))
    exact norm_second_coordinate_ne_zero hs hpN h
      ((CharP.intCast_eq_zero_iff (ZMod p) p b).2 hpB)
  have hUnit := (ZMod.isUnit_iff_coprime b.natAbs n).2 hcop
  have hUnit' : IsUnit (((b.natAbs : ℕ) : ℤ) : ZMod n) := by
    simpa only [Int.cast_natCast] using hUnit
  obtain hAbs | hAbs := Int.natAbs_eq b
  · rw [hAbs]
    exact hUnit'
  · rw [hAbs, Int.cast_neg, IsUnit.neg_iff]
    exact hUnit'

/-- The norm relation and an invertible second coordinate give a square root
of minus three in an arbitrary commutative ring. -/
theorem sq_neg_three_from_norm {R : Type*} [CommRing R] (a b c : R)
    (h : a ^ 2 - a * b + b ^ 2 = 0) (hc : b * c = 1) :
    ((2 * a - b) * c) ^ 2 = (-3 : R) := by
  have hr : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linear_combination 4 * h
  have hi : b ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, hc, one_pow]
  rw [mul_pow]
  linear_combination c ^ 2 * hr - 3 * hi

/-- The square root of minus three obtained from a given Eisenstein norm
representation of a squarefree modulus. -/
theorem square_root_from_norm {n : ℕ} (hs : Squarefree n)
    {a b : ℤ} (h : (n : ℤ) = a ^ 2 - a * b + b ^ 2) :
    ((2 * (a : ZMod n) - (b : ZMod n)) * (b : ZMod n)⁻¹) ^ 2 = -3 := by
  have hEq := congrArg (fun z : ℤ => (z : ZMod n)) h
  push_cast at hEq
  rw [ZMod.natCast_self] at hEq
  exact sq_neg_three_from_norm (a : ZMod n) (b : ZMod n) (b : ZMod n)⁻¹ hEq.symm
    (ZMod.mul_inv_of_unit _ (norm_second_coordinate_isUnit hs h))

/-- A squarefree Eisenstein norm is split at each of its prime divisors
when it is odd and prime to three. -/
theorem allSplit_of_hasNorm {n : ℕ} (hs : Squarefree n) (hn : Odd n)
    (h3 : ¬3 ∣ n) (h : HasNorm n) : AllSplit n := by
  obtain ⟨a, b, hab⟩ := h
  exact allSplit_of_square_neg_three hn h3
    ⟨_, by simpa only [pow_two] using (square_root_from_norm hs hab).symm⟩

/-- The split condition, an Eisenstein norm representation, and quadratic
residuosity of minus three are equivalent for odd squarefree moduli prime
to three. -/
theorem orientation_equivalences {n : ℕ} (hs : Squarefree n) (hn : Odd n)
    (h3 : ¬3 ∣ n) :
    (AllSplit n ↔ HasNorm n) ∧ (AllSplit n ↔ IsSquare (-3 : ZMod n)) :=
  ⟨⟨hasNorm_of_allSplit hs.ne_zero, allSplit_of_hasNorm hs hn h3⟩,
    ⟨square_neg_three_of_allSplit hs hn h3, allSplit_of_square_neg_three hn h3⟩⟩

end EisensteinOrientation


theorem solution (n : ℕ) (hs : Squarefree n) (hn : Odd n) (h3 : ¬ 3 ∣ n) :
    let split := ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 1
    let represents := ∃ a b : ℤ, (n : ℤ) = a ^ 2 - a * b + b ^ 2
    (split ↔ represents) ∧ (split ↔ IsSquare (-3 : ZMod n)) :=
  EisensteinOrientation.orientation_equivalences hs hn h3
