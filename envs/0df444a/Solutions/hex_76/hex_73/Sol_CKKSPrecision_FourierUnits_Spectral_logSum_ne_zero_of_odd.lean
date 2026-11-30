-- Prove2me | solution 1 for CKKSPrecision.FourierUnits.Spectral.logSum_ne_zero_of_odd
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:33:26.773426+00:00
-- url     : https://prove2.me/submissions/b276da2c-94f9-47aa-ae42-00106269aa3f

import Theorems.hex_8b.hex_07.Thm_CKKSPrecision_FourierUnits_Aux_cosZeta_one_eq_neg_log
import Theorems.hex_08.hex_b8.Thm_CKKSPrecision_FourierUnits_Aux_char_mod_two_pow
import Definitions.hex_1f.hex_f1.Def_CKKSPrecision_FourierUnits_logSum

set_option autoImplicit false

namespace CKKSAux_odd

open Complex HurwitzZeta

/-- `ZMod.LFunction` is homogeneous in the coefficient function. -/
lemma LFunction_const_mul {N : ℕ} [NeZero N] (c : ℂ) (Φ : ZMod N → ℂ) (s : ℂ) :
    ZMod.LFunction (fun k => c * Φ k) s = c * ZMod.LFunction Φ s := by
  simp only [ZMod.LFunction, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- `exp(2πi/N)^a` only depends on `a mod N`, and equals `exp(2πi (a mod N)/N)`. -/
lemma exp_pow_eq (N a : ℕ) (hN : 0 < N) :
    Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ a =
      Complex.exp (2 * Real.pi * Complex.I * (((a % N : ℕ) : ℝ) / (N : ℝ) : ℝ)) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ N = 1 := by
    rw [← Complex.exp_nat_mul, show (N : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ))
      = 2 * Real.pi * Complex.I by field_simp]
    exact Complex.exp_two_pi_mul_I
  conv_lhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, h1, one_pow, one_mul,
    ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- The value of `cosZeta` at the point of the circle attached to a unit residue. -/
lemma cosZeta_toAddCircle (N : ℕ) [NeZero N] (hN : 1 < N) (a : ℕ) (ha : a % N ≠ 0) :
    cosZeta (ZMod.toAddCircle ((a : ℕ) : ZMod N)) 1 =
      ((-Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ a‖ : ℝ) : ℂ) := by
  have hN0 : 0 < N := by omega
  rw [ZMod.toAddCircle_apply, ZMod.val_natCast,
    CKKSPrecision.FourierUnits.Aux.cosZeta_one_eq_neg_log, exp_pow_eq N a hN0]
  intro n hn
  have hpos : (0 : ℝ) < ((a % N : ℕ) : ℝ) / (N : ℝ) := by
    apply div_pos
    · exact_mod_cast Nat.pos_of_ne_zero ha
    · exact_mod_cast hN0
  have hlt : ((a % N : ℕ) : ℝ) / (N : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hN0)]
    exact_mod_cast Nat.mod_lt a hN0
  rw [hn] at hpos hlt
  have h1 : (0 : ℤ) < n := by exact_mod_cast hpos
  have h2 : n < (1 : ℤ) := by exact_mod_cast hlt
  omega

end CKKSAux_odd

open CKKSAux_odd Complex HurwitzZeta in
theorem solution (q k : ℕ) (hk : Odd k) : CKKSPrecision.FourierUnits.Spectral.logSum q k ≠ 0 := by
  have : NeZero (2 ^ (q + 3)) := ⟨by positivity⟩
  have hN1 : 1 < 2 ^ (q + 3) := by
    have : 2 ^ 0 < 2 ^ (q + 3) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    simpa using this
  have : Fact (1 < 2 ^ (q + 3)) := ⟨hN1⟩
  obtain ⟨χ, hprim, heven, hval, hsum⟩ := CKKSPrecision.FourierUnits.Aux.char_mod_two_pow q k hk
  -- χ is nontrivial
  have hχ1 : χ ≠ 1 := by
    intro h
    have hc := hprim
    rw [DirichletCharacter.isPrimitive_def, h, DirichletCharacter.conductor_one] at hc
    omega
  have hχinv : χ⁻¹ ≠ 1 := by
    intro h; exact hχ1 (inv_eq_one.mp h)
  have hL : DirichletCharacter.LFunction χ⁻¹ 1 ≠ 0 :=
    DirichletCharacter.LFunction_apply_one_ne_zero hχinv
  -- Fourier transform of χ
  have hneg : ∀ x : ZMod (2 ^ (q + 3)), χ (-x) = χ x := by
    intro x
    rw [show -x = -1 * x by ring, map_mul, heven, one_mul]
  have hF : ∀ x : ZMod (2 ^ (q + 3)), ZMod.dft (χ : ZMod (2 ^ (q + 3)) → ℂ) x =
      gaussSum χ ZMod.stdAddChar * (χ⁻¹ : DirichletCharacter ℂ (2 ^ (q + 3))) x := by
    intro x
    rw [DirichletCharacter.IsPrimitive.fourierTransform_eq_inv_mul_gaussSum hprim,
      MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hneg, mul_comm]
  have hG : gaussSum χ ZMod.stdAddChar ≠ 0 := by
    intro hG
    have h0 : ZMod.dft (χ : ZMod (2 ^ (q + 3)) → ℂ) = 0 := by
      funext x; rw [hF, hG, zero_mul]; rfl
    have h1 : (χ : ZMod (2 ^ (q + 3)) → ℂ) = 0 := by
      have := congrArg ZMod.dft.symm h0
      simpa using this
    have := congrFun h1 1
    simp at this
  have hLF : ZMod.LFunction (ZMod.dft (χ : ZMod (2 ^ (q + 3)) → ℂ)) 1 ≠ 0 := by
    have : ZMod.dft (χ : ZMod (2 ^ (q + 3)) → ℂ) =
        fun x => gaussSum χ ZMod.stdAddChar * (χ⁻¹ : DirichletCharacter ℂ (2 ^ (q + 3))) x := funext hF
    rw [this, LFunction_const_mul]
    exact mul_ne_zero hG hL
  -- explicit formula
  have hχ0 : χ 0 = 0 := MulChar.map_zero χ
  rw [ZMod.LFunction_dft _ (Or.inl hχ0), hsum] at hLF
  intro hS
  apply hLF
  have hterm : ∀ j : ℕ,
      expZeta (ZMod.toAddCircle (-((5 : ZMod (2 ^ (q + 3))) ^ j))) 1 +
        expZeta (ZMod.toAddCircle (-(-((5 : ZMod (2 ^ (q + 3))) ^ j)))) 1 =
      2 * ((-Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (q + 3) : ℕ) : ℂ)) ^ (5 ^ j)‖ : ℝ) : ℂ) := by
    intro j
    have hc : (5 : ZMod (2 ^ (q + 3))) ^ j = ((5 ^ j : ℕ) : ZMod (2 ^ (q + 3))) := by push_cast; rfl
    have hmod : 5 ^ j % 2 ^ (q + 3) ≠ 0 := by
      intro h0
      have h2 : 2 ∣ 5 ^ j := by
        have : 2 ^ (q + 3) ∣ 5 ^ j := Nat.dvd_of_mod_eq_zero h0
        exact (Dvd.intro_left _ (pow_succ 2 (q + 2)).symm).trans this
      have : 2 ∣ 5 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
      omega
    rw [neg_neg, map_neg, add_comm]
    have hcz := cosZeta_eq (ZMod.toAddCircle ((5 : ZMod (2 ^ (q + 3))) ^ j)) 1
    rw [show expZeta (ZMod.toAddCircle ((5 : ZMod (2 ^ (q + 3))) ^ j)) 1 +
        expZeta (-ZMod.toAddCircle ((5 : ZMod (2 ^ (q + 3))) ^ j)) 1 =
        2 * cosZeta (ZMod.toAddCircle ((5 : ZMod (2 ^ (q + 3))) ^ j)) 1 by rw [hcz]; ring, hc,
      cosZeta_toAddCircle (2 ^ (q + 3)) hN1 _ hmod]
  rw [Finset.sum_congr rfl (fun j _ => by rw [hterm j])]
  have hS' := hS
  unfold CKKSPrecision.FourierUnits.Spectral.logSum at hS'
  calc _ = -2 * ∑ j ∈ Finset.range (2 ^ (q + 1)),
        Complex.exp (((-2 * Real.pi * (j : ℝ) * (k : ℝ) / ((2 ^ (q + 1) : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / ((2 ^ (q + 3) : ℕ) : ℂ)) ^ (5 ^ j)‖ : ℝ) : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring
    _ = 0 := by rw [hS', mul_zero]
