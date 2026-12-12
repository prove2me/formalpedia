-- Prove2me | solution 1 for CubicAmplitude.split_semiprime_amplitude_counts
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T10:44:08.213295+00:00
-- url     : https://prove2.me/submissions/6d72d8bc-22f3-46af-a721-b9dd395093c2

import Mathlib
import Theorems.hex_b9.hex_c9.Thm_CubicAmplitude_amplitude_grid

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

namespace RSACubicWave

private theorem stdAddChar_natCast {n : ℕ} [NeZero n] (k : ℕ) :
    ZMod.stdAddChar (k : ZMod n) =
      Complex.exp (2 * Real.pi * Complex.I * k / n) := by
  exact_mod_cast ZMod.stdAddChar_coe (N := n) (k : ℤ)

/-- The additive-character normalization matches the defining exponential sum. -/
theorem wave_eq_sum_exp {n : ℕ} [NeZero n] (a : ZMod n) :
    wave n a = ∑ x : ZMod n, Complex.exp
      (2 * Real.pi * Complex.I * ((a.val : ℂ) * (x.val : ℂ) ^ 3) / n) := by
  unfold wave
  apply Finset.sum_congr rfl
  intro x _
  calc
    ZMod.stdAddChar (a * x ^ 3) =
        ZMod.stdAddChar ((a.val * x.val ^ 3 : ℕ) : ZMod n) := by
      rw [Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    _ = _ := by rw [stdAddChar_natCast, Nat.cast_mul, Nat.cast_pow]

private theorem stdAddChar_mul_val {p q : ℕ} [NeZero p] [NeZero q] [NeZero (p * q)]
    (x : ZMod p) :
    ZMod.stdAddChar ((q : ZMod (p * q)) * (x.val : ZMod (p * q))) = ZMod.stdAddChar x := by
  have hx := stdAddChar_natCast (n := p) x.val
  rw [ZMod.natCast_zmod_val x] at hx
  rw [← Nat.cast_mul, stdAddChar_natCast, hx]
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  congr 1
  field_simp

private theorem stdAddChar_mul_val_right {p q : ℕ} [NeZero p] [NeZero q]
    [NeZero (p * q)] (x : ZMod q) :
    ZMod.stdAddChar ((p : ZMod (p * q)) * (x.val : ZMod (p * q))) = ZMod.stdAddChar x := by
  have hx := stdAddChar_natCast (n := q) x.val
  rw [ZMod.natCast_zmod_val x] at hx
  rw [← Nat.cast_mul, stdAddChar_natCast, hx]
  push_cast
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  congr 1
  field_simp

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]

omit [Fact q.Prime] in
theorem crt_modulus_ne_zero_left (h : p.Coprime q) : (q : ZMod p) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mp h

omit [Fact p.Prime] in
theorem crt_modulus_ne_zero_right (h : p.Coprime q) : (p : ZMod q) ≠ 0 := by
  rw [ne_eq, ZMod.natCast_eq_zero_iff]
  exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp h.symm

theorem stdAddChar_crt (h : p.Coprime q) (z : ZMod (p * q)) :
    ZMod.stdAddChar z =
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).1 * (q : ZMod p)⁻¹) *
      ZMod.stdAddChar ((ZMod.chineseRemainder h z).2 * (p : ZMod q)⁻¹) := by
  let e := ZMod.chineseRemainder h
  let u := (e z).1 * (q : ZMod p)⁻¹
  let v := (e z).2 * (p : ZMod q)⁻¹
  change ZMod.stdAddChar z = ZMod.stdAddChar u * ZMod.stdAddChar v
  have hu : (q : ZMod p) * u = (e z).1 := by
    dsimp only [u]
    rw [mul_left_comm, mul_inv_cancel₀ (crt_modulus_ne_zero_left h), mul_one]
  have hv : (p : ZMod q) * v = (e z).2 := by
    dsimp only [v]
    rw [mul_left_comm, mul_inv_cancel₀ (crt_modulus_ne_zero_right h), mul_one]
  have split : (q : ZMod (p * q)) * (u.val : ZMod (p * q)) + (p : ZMod (p * q)) * (v.val : ZMod (p * q)) = z := by
    apply e.injective
    simp only [map_add, map_mul, map_natCast]
    apply Prod.ext
    · simp [hu]
    · simp [hv]
  calc
    ZMod.stdAddChar z =
        ZMod.stdAddChar ((q : ZMod (p * q)) * (u.val : ZMod (p * q)) + (p : ZMod (p * q)) * (v.val : ZMod (p * q))) :=
      congrArg ZMod.stdAddChar split.symm
    _ = ZMod.stdAddChar u * ZMod.stdAddChar v := by
      rw [AddChar.map_add_eq_mul, stdAddChar_mul_val, stdAddChar_mul_val_right]

theorem wave_mul (h : p.Coprime q) (a : ZMod (p * q)) :
    wave (p * q) a =
      wave p ((ZMod.chineseRemainder h a).1 * (q : ZMod p)⁻¹) *
      wave q ((ZMod.chineseRemainder h a).2 * (p : ZMod q)⁻¹) := by
  classical
  let e := ZMod.chineseRemainder h
  let b := (e a).1 * (q : ZMod p)⁻¹
  let c := (e a).2 * (p : ZMod q)⁻¹
  calc
    wave (p * q) a = ∑ x : ZMod (p * q),
        (ZMod.stdAddChar (b * (e x).1 ^ 3) * ZMod.stdAddChar (c * (e x).2 ^ 3)) := by
      unfold wave
      apply Finset.sum_congr rfl
      intro x _
      simp only [stdAddChar_crt h (a * x ^ 3), ← show e = ZMod.chineseRemainder h from rfl,
        map_mul, map_pow, Prod.fst_mul, Prod.snd_mul,
        b, c]
      congr 2 <;> simp [pow_succ, mul_left_comm, mul_comm]
    _ = ∑ y : ZMod p × ZMod q,
        (ZMod.stdAddChar (b * y.1 ^ 3) * ZMod.stdAddChar (c * y.2 ^ 3)) :=
      e.toEquiv.sum_comp (fun y : ZMod p × ZMod q =>
        ZMod.stdAddChar (b * y.1 ^ 3) * ZMod.stdAddChar (c * y.2 ^ 3))
    _ = wave p b * wave q c := by
      rw [Fintype.sum_prod_type]
      unfold wave
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y _
      symm
      apply Finset.mul_sum

theorem crt_wave_coeff_ne_zero_left (h : p.Coprime q) {a : ZMod (p * q)} (ha : IsUnit a) :
    (ZMod.chineseRemainder h a).1 * (q : ZMod p)⁻¹ ≠ 0 :=
  mul_ne_zero ((ha.map ((RingHom.fst (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder h).toRingHom)).ne_zero)
    (inv_ne_zero (crt_modulus_ne_zero_left h))

theorem crt_wave_coeff_ne_zero_right (h : p.Coprime q) {a : ZMod (p * q)} (ha : IsUnit a) :
    (ZMod.chineseRemainder h a).2 * (p : ZMod q)⁻¹ ≠ 0 :=
  mul_ne_zero ((ha.map ((RingHom.snd (ZMod p) (ZMod q)).comp
    (ZMod.chineseRemainder h).toRingHom)).ne_zero)
    (inv_ne_zero (crt_modulus_ne_zero_right h))

end RSACubicWave

namespace RSACubicWave
variable {p : ℕ} [Fact p.Prime]
theorem exists_cubic_wave_generator :
    ∃ g : (ZMod p)ˣ, ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g :=
  IsCyclic.exists_monoid_generator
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

open scoped BigOperators
open Finset


namespace RSACubicWave

private theorem wave_cube_shift {n : ℕ} [NeZero n] (a : ZMod n) (b : (ZMod n)ˣ) :
    wave n (a * (b : ZMod n) ^ 3) = wave n a := by
  unfold wave
  calc
    _ = ∑ x : ZMod n, ZMod.stdAddChar (a * ((Units.mulLeft b) x) ^ 3) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Units.mulLeft_apply, mul_pow, mul_assoc]
    _ = _ := Equiv.sum_comp (Units.mulLeft b) (fun x => ZMod.stdAddChar (a * x ^ 3))

private theorem orderOf_generator {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    orderOf g = p - 1 := by
  rw [orderOf_eq_card_of_forall_mem_powers hg, Nat.card_eq_fintype_card, ZMod.card_units]

private noncomputable def generatorExponents {p : ℕ} [Fact p.Prime] (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    Fin (orderOf g) ≃ (ZMod p)ˣ :=
  Equiv.ofBijective (fun i => g ^ (i : ℕ)) (by
    constructor
    · intro i j h
      exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt h)
    · intro u
      obtain ⟨j, rfl⟩ := hg u
      exact ⟨⟨j % orderOf g, Nat.mod_lt _ (orderOf_pos g)⟩, pow_mod_orderOf g j⟩)

private noncomputable def cubicCosetExponents {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (g : (ZMod p)ˣ) (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    Fin ((p - 1) / 3) × Fin 3 ≃ (ZMod p)ˣ :=
  finProdFinEquiv.trans ((finCongr (by rw [orderOf_generator g hg]; omega)).trans
    (generatorExponents g hg))

private theorem cubicCosetExponents_apply {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (g : (ZMod p)ˣ) (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g)
    (ij : Fin ((p - 1) / 3) × Fin 3) :
    cubicCosetExponents hp g hg ij = g ^ ((ij.2 : ℕ) + 3 * (ij.1 : ℕ)) := rfl

private theorem wave_cubicCosetExponents {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1)
    (g : (ZMod p)ˣ) (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g)
    (ij : Fin ((p - 1) / 3) × Fin 3) :
    wave p (cubicCosetExponents hp g hg ij : ZMod p) =
      wave p ((g : ZMod p) ^ (ij.2 : ℕ)) := by
  rw [cubicCosetExponents_apply, pow_add, mul_comm 3, pow_mul, Units.val_mul]
  simpa only [Units.val_pow_eq_pow_val] using wave_cube_shift
    ((g : ZMod p) ^ (ij.2 : ℕ)) (g ^ (ij.1 : ℕ))

private noncomputable def twistedCRT {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p.Coprime q) :
    (ZMod (p * q))ˣ ≃ (ZMod p)ˣ × (ZMod q)ˣ :=
  ((Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits).toEquiv.trans
    ((Equiv.mulRight (Units.mk0 (q : ZMod p) (crt_modulus_ne_zero_left h))⁻¹).prodCongr
      (Equiv.mulRight (Units.mk0 (p : ZMod q) (crt_modulus_ne_zero_right h))⁻¹))

private theorem wave_twistedCRT {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p.Coprime q)
    (u : (ZMod (p * q))ˣ) :
    wave (p * q) ↑u = wave p ((twistedCRT h u).1 : ZMod p) *
      wave q ((twistedCRT h u).2 : ZMod q) := by
  rw [wave_mul h]
  rfl

private theorem card_filter_from_grid {U A B : Type*} [Fintype U] [Fintype A] [Fintype B]
    (e : A × B ≃ U) (f : U → ℝ) (g : B → ℝ)
    (h : ∀ a b, f (e (a,b)) = g b) (t : ℝ) :
    (Finset.univ.filter (fun u : U => t ≤ f u)).card =
      Fintype.card A * (Finset.univ.filter (fun b : B => t ≤ g b)).card := by
  classical
  let e₀ : A × {b : B // t ≤ g b} ≃ {x : A × B // t ≤ g x.2} :=
    ⟨fun a => ⟨(a.1, a.2.1), a.2.2⟩, fun x => (x.1.1, ⟨x.1.2, x.2⟩),
      fun _ => rfl, fun _ => rfl⟩
  let e₁ : {x : A × B // t ≤ g x.2} ≃ {u : U // t ≤ f u} :=
    e.subtypeEquiv fun ⟨a,b⟩ => by rw [h a b]
  simpa only [Fintype.card_prod, Fintype.card_subtype] using
    (Fintype.card_congr (e₀.trans e₁)).symm

private noncomputable def rePeriod (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) (i : Fin 3) : ℝ :=
  (wave p ((g : ZMod p) ^ (i : ℕ))).re

private theorem rePeriod_moments (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1) (g : (ZMod p)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g) :
    ∑ i, rePeriod p g i = 0 ∧ ∑ i, rePeriod p g i ^ 2 = 6 * (p : ℝ) := by
  have h := wave_coset_real_moments p hp 1 one_ne_zero g hg
  simp only [one_mul] at h
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simpa [rePeriod] using And.intro h.1 h.2.1

private theorem norm_wave_eq_abs_rePeriod (p : ℕ) [Fact p.Prime] (hp : p % 3 = 1)
    (g : (ZMod p)ˣ) (i : Fin 3) :
    ‖wave p ((g : ZMod p) ^ (i : ℕ))‖ = |rePeriod p g i| :=
  (Complex.abs_re_eq_norm.mpr (wave_im_eq_zero_of_mod_three_eq_one p hp _
    (pow_ne_zero _ g.ne_zero))).symm

private noncomputable def frequencyGrid {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p.Coprime q) (hp : p % 3 = 1) (hq : q % 3 = 1)
    (g : (ZMod p)ˣ) (k : (ZMod q)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g)
    (hk : ∀ u : (ZMod q)ˣ, u ∈ Submonoid.powers k) :
    ((Fin ((p - 1) / 3) × Fin ((q - 1) / 3)) × Fin 3 × Fin 3) ≃ (ZMod (p * q))ˣ :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    (((cubicCosetExponents hp g hg).prodCongr (cubicCosetExponents hq k hk)).trans
      (twistedCRT h).symm)

private theorem norm_wave_frequencyGrid {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p.Coprime q) (hp : p % 3 = 1) (hq : q % 3 = 1)
    (g : (ZMod p)ˣ) (k : (ZMod q)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g)
    (hk : ∀ u : (ZMod q)ˣ, u ∈ Submonoid.powers k)
    (u : Fin ((p - 1) / 3) × Fin ((q - 1) / 3)) (i : Fin 3 × Fin 3) :
    ‖wave (p * q) (frequencyGrid h hp hq g k hg hk (u,i) : ZMod (p * q))‖ =
      |rePeriod p g i.1 * rePeriod q k i.2| := by
  rw [wave_twistedCRT h]
  have hev : twistedCRT h (frequencyGrid h hp hq g k hg hk (u,i)) =
      (cubicCosetExponents hp g hg (u.1,i.1), cubicCosetExponents hq k hk (u.2,i.2)) := by
    simp [frequencyGrid, Equiv.prodProdProdComm]
  rw [hev]
  simp only [wave_cubicCosetExponents, norm_mul, norm_wave_eq_abs_rePeriod p hp,
    norm_wave_eq_abs_rePeriod q hq, abs_mul]

/-- Every cubic product cell has exactly `((p-1)/3)*((q-1)/3)` unit frequencies. -/
theorem cubic_wave_uniform_cells {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p.Coprime q) (hp : p % 3 = 1) (hq : q % 3 = 1)
    (g : (ZMod p)ˣ) (k : (ZMod q)ˣ)
    (hg : ∀ u : (ZMod p)ˣ, u ∈ Submonoid.powers g)
    (hk : ∀ u : (ZMod q)ˣ, u ∈ Submonoid.powers k) (t : ℝ) :
    (Finset.univ.filter (fun u : (ZMod (p * q))ˣ => t ≤ ‖wave (p * q) u‖)).card =
      ((p - 1) / 3) * ((q - 1) / 3) *
        (Finset.univ.filter (fun i : Fin 3 × Fin 3 => t ≤
          |(wave p ((g : ZMod p) ^ (i.1 : ℕ))).re *
            (wave q ((k : ZMod q) ^ (i.2 : ℕ))).re|)).card := by
  have hc := card_filter_from_grid (frequencyGrid h hp hq g k hg hk) (fun u => ‖wave (p * q) u‖)
      (fun i => |rePeriod p g i.1 * rePeriod q k i.2|)
      (norm_wave_frequencyGrid h hp hq g k hg hk) t
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  rw [hc]
  congr 1

/-- The proportions of unit frequencies above the three stated amplitude thresholds
are at least (4/9), (1/3), and (1/9), expressed by finite cardinalities. -/
theorem cubic_wave_split_amplitude_counts {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (hp : p % 3 = 1) (hq : q % 3 = 1) :
    let count := fun t : ℝ =>
      (Finset.univ.filter (fun u : (ZMod (p * q))ˣ => t ≤ ‖wave (p * q) u‖)).card
    4 * Nat.totient (p * q) ≤ 9 * count (Real.sqrt (p * q : ℝ)) ∧
    Nat.totient (p * q) ≤ 3 * count (Real.sqrt (3 * (p * q : ℝ))) ∧
    Nat.totient (p * q) ≤ 9 * count (3 * Real.sqrt (p * q : ℝ)) := by
  dsimp only
  have pp : p.Prime := Fact.out
  have qq : q.Prime := Fact.out
  have h := (Nat.coprime_primes pp qq).mpr hne
  obtain ⟨g, hg⟩ := exists_cubic_wave_generator (p := p)
  obtain ⟨k, hk⟩ := exists_cubic_wave_generator (p := q)
  obtain ⟨hvs, hvq⟩ := rePeriod_moments p hp g hg
  obtain ⟨hws, hwq⟩ := rePeriod_moments q hq k hk
  obtain ⟨ha, hb, hc⟩ := CubicAmplitude.amplitude_grid (rePeriod p g) (rePeriod q k)
    p q (Nat.cast_nonneg p) (Nat.cast_nonneg q) hvs hws hvq hwq
  let d := ((p - 1) / 3) * ((q - 1) / 3)
  have hphi : Nat.totient (p * q) = 9 * d := calc
    _ = (p - 1) * (q - 1) := by rw [Nat.totient_mul h, Nat.totient_prime pp, Nat.totient_prime qq]
    _ = (3 * ((p - 1) / 3)) * (3 * ((q - 1) / 3)) := congrArg₂ (· * ·) (by omega) (by omega)
    _ = _ := by dsimp [d]; ring
  have hcount (s : ℝ) :
      (Finset.univ.filter (fun u : (ZMod (p * q))ˣ => s ≤ ‖wave (p * q) u‖)).card =
        d * (Finset.univ.filter (fun i : Fin 3 × Fin 3 =>
          s ≤ |rePeriod p g i.1 * rePeriod q k i.2|)).card :=
    cubic_wave_uniform_cells h hp hq g k hg hk s
  rw [hphi, hcount, hcount, hcount]
  refine ⟨?_, ?_, ?_⟩
  · rw [show 4 * (9 * d) = 9 * (d * 4) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha)
  · rw [show 9 * d = 3 * (d * 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)
  · rw [show 9 * d = 9 * (d * 1) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)

/-- If the left prime is inert modulo three, the complete cubic sum vanishes on units. -/
theorem cubic_wave_inert_vanishes {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (hp : p % 3 = 2) (u : (ZMod (p * q))ˣ) :
    wave (p * q) ↑u = 0 := by
  have h := (Nat.coprime_primes (Fact.out : p.Prime) (Fact.out : q.Prime)).mpr hne
  rw [wave_mul h, wave_eq_zero_of_mod_three_eq_two p hp
    (crt_wave_coeff_ne_zero_left h u.isUnit), zero_mul]

end RSACubicWave

theorem solution (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (hp : p % 3 = 1) (hq : q % 3 = 1) :
    let count := fun t : ℝ =>
      (Finset.univ.filter (fun u : (ZMod (p * q))ˣ =>
        t ≤ ‖∑ x : ZMod (p * q), ZMod.stdAddChar ((u : ZMod (p * q)) * x ^ 3)‖)).card
    4 * Nat.totient (p * q) ≤ 9 * count (Real.sqrt (p * q : ℝ)) ∧
    Nat.totient (p * q) ≤ 3 * count (Real.sqrt (3 * (p * q : ℝ))) ∧
    Nat.totient (p * q) ≤ 9 * count (3 * Real.sqrt (p * q : ℝ)) :=
  RSACubicWave.cubic_wave_split_amplitude_counts hne hp hq

