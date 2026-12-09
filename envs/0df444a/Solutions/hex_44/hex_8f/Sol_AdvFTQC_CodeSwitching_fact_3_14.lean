-- Prove2me | solution 1 for AdvFTQC.CodeSwitching.fact_3_14
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:20:44.859147+00:00
-- url     : https://prove2.me/submissions/f70ead2c-16d0-41ac-9b91-cc3ba27526d4

import Mathlib
import Definitions.hex_1a.hex_30.Def_AdvFTQC_CodeSwitching_Qudits

open scoped BigOperators Matrix
open scoped BigOperators Matrix

open AdvFTQC.CodeSwitching in
/-- `traceChar` as an additive character `F → ℂ`. -/
noncomputable def cs314Psi (F : Type) [Field F] [Fintype F] [DecidableEq F] : AddChar F ℂ :=
  letI := ZMod.algebra F (ringChar F)
  haveI : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  (ZMod.stdAddChar (N := ringChar F)).compAddMonoidHom
    (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

open AdvFTQC.CodeSwitching in
theorem cs314_psi_eq {F : Type} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    traceChar F x = cs314Psi F x := by
  let _ := ZMod.algebra F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  simp only [cs314Psi, traceChar, AddChar.compAddMonoidHom_apply, ZMod.stdAddChar_apply,
    ZMod.toCircle_apply, LinearMap.toAddMonoidHom_coe]

theorem cs314_prim {F : Type} [Field F] [Fintype F] [DecidableEq F] :
    (cs314Psi F).IsPrimitive := by
  let _ := ZMod.algebra F (ringChar F)
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  intro a ha h1
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F ha
  have := congrArg (fun f => f b) (congrArg DFunLike.coe h1)
  simp only [AddChar.mulShift_apply, AddChar.one_apply, cs314Psi,
    AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe] at this
  rw [← (ZMod.stdAddChar (N := ringChar F)).map_zero_eq_one,
    ZMod.injective_stdAddChar.eq_iff] at this
  exact hb this

open AdvFTQC.CodeSwitching in
theorem cs314_sum {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    ∑ x : F, traceChar F (x * c) = if c = 0 then (Fintype.card F : ℂ) else 0 := by
  simp only [cs314_psi_eq]
  rw [AddChar.sum_mulShift c cs314_prim]
  split_ifs <;> simp

open AdvFTQC.CodeSwitching in
theorem cs314_add {F : Type} [Field F] [Fintype F] [DecidableEq F] (u v : F) :
    traceChar F (u + v) = traceChar F u * traceChar F v := by
  simp only [cs314_psi_eq, AddChar.map_add_eq_mul]

open AdvFTQC.CodeSwitching in
theorem cs314_star {F : Type} [Field F] [Fintype F] [DecidableEq F] (u : F) :
    star (traceChar F u) = traceChar F (-u) := by
  simp only [cs314_psi_eq, AddChar.map_neg_eq_conj]
  rfl

open AdvFTQC.CodeSwitching in
theorem cs314_sqrt {F : Type} [Fintype F] :
    ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) * ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) =
      (Fintype.card F : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

open AdvFTQC.CodeSwitching in
/-- Orthogonality over one qudit: `(1/q) Σ_x χ(x c) = [c = 0]`. -/
theorem cs314_sum1 {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    ∑ j : Unit → F, traceChar F (j () * c) / (Fintype.card F : ℂ) = if c = 0 then 1 else 0 := by
  rw [← Finset.sum_div, show ∑ i : Unit → F, traceChar F (i () * c) = ∑ x : F, traceChar F (x * c)
    from (Equiv.funUnique Unit F).sum_comp (fun x => traceChar F (x * c)), cs314_sum]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs
  · exact div_self hq
  · exact zero_div _

open AdvFTQC.CodeSwitching in
theorem cs314_g1 {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    hadamard * gateZ a * (hadamard)ᴴ = gateX (-a) := by
  ext y w
  simp only [hadamard, hadamardPow, gateZ, gateX, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Fintype.card_unit, pow_one, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key : ∀ j : Unit → F,
      traceChar F (j ⬝ᵥ y) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) * traceChar F (a * j ()) *
        star (traceChar F (j ⬝ᵥ w) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)) =
      traceChar F (j () * (y () + a - w ())) / (Fintype.card F : ℂ) := by
    intro j
    rw [star_div₀, cs314_star, Complex.star_def, Complex.conj_ofReal, ← cs314_sqrt]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
    rw [show ∀ A B C s : ℂ, A / s * B * (C / s) = A * B * C / (s * s) from
      fun A B C s => by ring, ← cs314_add, ← cs314_add]
    congr 2
    simp only [PUnit.default_eq_unit]
    ring
  rw [Finset.sum_congr rfl (fun j _ => key j), cs314_sum1]
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination h

open AdvFTQC.CodeSwitching in
theorem cs314_g2 {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (hadamard)ᴴ * gateZ a * hadamard = gateX a := by
  ext y w
  simp only [hadamard, hadamardPow, gateZ, gateX, Matrix.mul_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, Fintype.card_unit, pow_one, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have key : ∀ j : Unit → F,
      star (traceChar F (y ⬝ᵥ j) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)) *
        traceChar F (a * j ()) *
        (traceChar F (w ⬝ᵥ j) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ)) =
      traceChar F (j () * (w () + a - y ())) / (Fintype.card F : ℂ) := by
    intro j
    rw [star_div₀, cs314_star, Complex.star_def, Complex.conj_ofReal, ← cs314_sqrt]
    simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton]
    rw [show ∀ A B C s : ℂ, A / s * B * (C / s) = A * B * C / (s * s) from
      fun A B C s => by ring, ← cs314_add, ← cs314_add]
    congr 2
    simp only [PUnit.default_eq_unit]
    ring
  rw [Finset.sum_congr rfl (fun j _ => key j), cs314_sum1]
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination -h

open AdvFTQC.CodeSwitching in
theorem cs314_sumF {F : Type} [Field F] [Fintype F] [DecidableEq F] (c : F) :
    ∑ x : F, traceChar F (x * c) / (Fintype.card F : ℂ) = if c = 0 then 1 else 0 := by
  rw [← Finset.sum_div, cs314_sum]
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  split_ifs
  · exact div_self hq
  · exact zero_div _

open AdvFTQC.CodeSwitching in
theorem cs314_g3 {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    (hadamardPow : Op F (Fin 2)) * gateCX a * (hadamardPow : Op F (Fin 2))ᴴ =
      (gateCX (-a)).submatrix (fun x => x ∘ Equiv.swap 0 1) (fun x => x ∘ Equiv.swap 0 1) := by
  ext y w
  simp only [hadamardPow, gateCX, Matrix.mul_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Matrix.conjTranspose_apply, Fintype.card_fin, Function.comp_apply, mul_ite, mul_one, mul_zero]
  have inner : ∀ j : Fin 2 → F, (∑ k : Fin 2 → F,
      if k 0 = j 0 ∧ k 1 = a * j 0 + j 1 then
        traceChar F (k ⬝ᵥ y) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2 else 0) =
      traceChar F (![j 0, a * j 0 + j 1] ⬝ᵥ y) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2 := by
    intro j
    have hc : ∀ k : Fin 2 → F, (k 0 = j 0 ∧ k 1 = a * j 0 + j 1) ↔ k = ![j 0, a * j 0 + j 1] := by
      intro k
      constructor
      · rintro ⟨h0, h1⟩
        funext i
        fin_cases i
        · simpa using h0
        · simpa using h1
      · rintro rfl
        simp
    simp only [hc]
    rw [Finset.sum_ite_eq']
    simp
  have key : ∀ j : Fin 2 → F,
      traceChar F (![j 0, a * j 0 + j 1] ⬝ᵥ y) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2 *
        star (traceChar F (j ⬝ᵥ w) / ((Real.sqrt (Fintype.card F) : ℝ) : ℂ) ^ 2) =
      ∏ i : Fin 2, traceChar F (j i * ![y 0 + a * y 1 - w 0, y 1 - w 1] i) /
        (Fintype.card F : ℂ) := by
    intro j
    rw [star_div₀, cs314_star, star_pow, Complex.star_def, Complex.conj_ofReal, pow_two,
      cs314_sqrt]
    simp only [dotProduct, Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show ∀ A C q : ℂ, A / q * (C / q) = A * C / (q * q) from fun A C q => by ring,
      show ∀ A C q : ℂ, A / q * (C / q) = A * C / (q * q) from fun A C q => by ring,
      ← cs314_add, ← cs314_add]
    congr 2
    ring
  simp only [inner]
  rw [Finset.sum_congr rfl (fun j _ => key j), ← Fintype.prod_sum (κ := fun _ => F)
    (fun (i : Fin 2) (x : F) => traceChar F (x * ![y 0 + a * y 1 - w 0, y 1 - w 1] i) /
      (Fintype.card F : ℂ)), Fin.prod_univ_two]
  simp only [cs314_sumF, Matrix.cons_val_zero, Matrix.cons_val_one, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  by_cases h1 : y 1 = w 1
  · by_cases h0 : y 0 = -a * w 1 + w 0
    · rw [if_pos (by rw [h0, h1]; ring), if_pos (by rw [h1]; ring), if_pos ⟨h1, h0⟩, mul_one]
    · rw [if_neg (by intro h; apply h0; rw [← h1]; linear_combination h), zero_mul,
        if_neg (fun h => h0 h.2)]
  · rw [if_neg (show ¬ (y 1 - w 1 = 0) from fun h => h1 (sub_eq_zero.mp h)), mul_zero,
      if_neg (fun h => h1 h.1)]

open AdvFTQC.CodeSwitching in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] (a : F) :
    hadamard * gateZ a * (hadamard)ᴴ = gateX (-a) ∧
    (hadamard)ᴴ * gateZ a * hadamard = gateX a ∧
    (hadamardPow : Op F (Fin 2)) * gateCX a * (hadamardPow : Op F (Fin 2))ᴴ =
      (gateCX (-a)).submatrix (fun x => x ∘ Equiv.swap 0 1) (fun x => x ∘ Equiv.swap 0 1) :=
  ⟨cs314_g1 a, cs314_g2 a, cs314_g3 a⟩
