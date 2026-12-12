-- Prove2me | solution 1 for PerfCompQPS.eq_5_1
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-12T00:20:18.508343+00:00
-- url     : https://prove2.me/submissions/0935bd59-dfc4-4a3f-ab00-2153ad7f7a1e

import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates
import Theorems.hex_79.hex_81.Thm_QMAPerfectCompleteness_Main_CircuitProof_acceptance_complement_posSemidef
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

open Matrix PerfCompQPS QMAPerfectCompleteness.Main
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace AcceptanceArithmetic

private abbrev gaussian := GaussianInt.toComplex.range

private lemma phase_mem : Complex.I ∈ gaussian := by
  refine ⟨⟨0, 1⟩, ?_⟩
  change ((⟨0, 1⟩ : GaussianInt) : ℂ) = _
  simp [GaussianInt.toComplex_def']

private lemma conj_mem {z : ℂ} (hz : z ∈ gaussian) : star z ∈ gaussian := by
  obtain ⟨w, rfl⟩ := hz
  exact ⟨star w, GaussianInt.toComplex_star w⟩

private noncomputable abbrev rootTwo : ℂ := (Real.sqrt 2 : ℝ)

private lemma classical_entries {n : ℕ} (f : Basis n → Basis n) (y x : Basis n) :
    1 * classicalMatrix f y x ∈ gaussian := by
  rw [one_mul, classicalMatrix, Matrix.of_apply]
  split <;> simp

private lemma local_gate (g : Fin Gq.length) (y x : Basis (Gq.get g).arity) :
    (if g.val = 0 then rootTwo else 1) * (Gq.get g).matrix y x ∈ gaussian := by
  classical
  have hn : rootTwo ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  revert y x
  fin_cases g
  · change ∀ y x : Basis 1, rootTwo * hadamardMatrix y x ∈ gaussian
    intro y x
    change rootTwo * (if y 0 && x 0 then -rootTwo⁻¹ else rootTwo⁻¹) ∈ gaussian
    split <;> simp [hn]
  · intro y x
    exact classical_entries _ _ _
  · intro y x
    exact classical_entries _ _ _
  · change ∀ y x : Basis 1, 1 * sMatrix y x ∈ gaussian
    intro y x
    change 1 * (if y = x then (if x 0 then Complex.I else 1) else 0) ∈ gaussian
    rw [one_mul]
    split
    · split
      · exact phase_mem
      · exact gaussian.one_mem
    · exact gaussian.zero_mem

private lemma instr_entries {n : ℕ} (i : Instr Gq n) (y x : Basis n) :
    (if i.gate.val = 0 then rootTwo else 1) * i.matrix y x ∈ gaussian := by
  classical
  simp only [Instr.matrix, Matrix.of_apply]
  by_cases h : ∀ w, (∀ a, i.targets a ≠ w) → y w = x w
  · rw [if_pos h]
    exact local_gate i.gate _ _
  · rw [if_neg h, mul_zero]
    exact gaussian.zero_mem

private lemma product_entries {α β γ : Type*} [Fintype β]
    {A : Matrix α β ℂ} {B : Matrix β γ ℂ} {a b : ℂ}
    (ha : ∀ i j, a * A i j ∈ gaussian) (hb : ∀ i j, b * B i j ∈ gaussian)
    (i : α) (j : γ) : (a * b) * (A * B) i j ∈ gaussian := by
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply gaussian.sum_mem
  intro k _
  convert gaussian.mul_mem (ha i k) (hb k j) using 1
  ring

private lemma circuit_entries {n : ℕ} (gs : List (Instr Gq n)) (y x : Basis n) :
    rootTwo ^ hadamardCount gs * circuitMatrix gs y x ∈ gaussian := by
  classical
  induction gs generalizing y x with
  | nil =>
    change 1 * (1 : Matrix (Basis n) (Basis n) ℂ) y x ∈ gaussian
    rw [one_mul, Matrix.one_apply]
    split <;> simp
  | cons i gs ih =>
    have hs : rootTwo ^ hadamardCount (i :: gs) =
        rootTwo ^ hadamardCount gs * (if i.gate.val = 0 then rootTwo else 1) := by
      by_cases hi : i.gate.val = 0 <;> simp [hadamardCount, hi, pow_succ]
    rw [hs, circuitMatrix]
    exact product_entries ih (instr_entries i) y x

private lemma acceptance_entries (V : Verifier Gq) (i j : V.Proof) :
    (2 : ℂ) ^ hadamardCount V.gates * V.acceptanceOperator i j ∈ gaussian := by
  classical
  let t := rootTwo ^ hadamardCount V.gates
  have hA (y x) : 1 * V.ancillaZero y x ∈ gaussian := by
    simp only [Verifier.ancillaZero, Matrix.of_apply, one_mul]
    split <;> simp
  have hAt (y x) : 1 * V.ancillaZeroᴴ y x ∈ gaussian := by
    simpa [Matrix.conjTranspose_apply] using conj_mem (hA x y)
  have hU (y x) : t * V.unitary y x ∈ gaussian := circuit_entries V.gates y x
  have ht : star t = t := by simp [t, rootTwo, star_pow]
  have hUt (y x) : t * V.unitaryᴴ y x ∈ gaussian := by
    simpa [Matrix.conjTranspose_apply, ht, mul_comm] using conj_mem (hU x y)
  have hP (y x) : 1 * V.acceptProjector y x ∈ gaussian := by
    simp only [Verifier.acceptProjector, Matrix.diagonal_apply, one_mul]
    split <;> first | split <;> simp | simp
  have hsq : rootTwo * rootTwo = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hh : t * t = 2 ^ hadamardCount V.gates := by rw [← mul_pow, hsq]
  simpa only [one_mul, mul_one, hh, Verifier.acceptanceOperator] using
    product_entries (product_entries (product_entries (product_entries hAt hUt) hP) hU) hA i j

private lemma power_entries (V : Verifier Gq) (d : ℕ) (i j : V.Proof) :
    (2 : ℂ) ^ (hadamardCount V.gates * d) * ((1 + V.acceptanceOperator) ^ d) i j ∈ gaussian := by
  classical
  have hb (y x : V.Proof) : (2 : ℂ) ^ hadamardCount V.gates *
      (1 + V.acceptanceOperator) y x ∈ gaussian := by
    rw [Matrix.add_apply, mul_add]
    apply gaussian.add_mem _ (acceptance_entries V y x)
    rw [Matrix.one_apply]
    split
    · have htwo : (2 : ℂ) ∈ gaussian := by
        rw [← one_add_one_eq_two]
        exact gaussian.add_mem gaussian.one_mem gaussian.one_mem
      simpa only [mul_one] using gaussian.pow_mem htwo (hadamardCount V.gates)
    · simp
  induction d generalizing i j with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul, Matrix.one_apply]
    split <;> simp
  | succ d ih =>
    rw [Nat.mul_succ, pow_add, pow_succ]
    exact product_entries ih hb i j

private lemma acceptance_nonneg (V : Verifier Gq) : 0 ≤ V.acceptanceOperator := by
  have hp : V.acceptProjector.PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro w
    change (0 : ℂ) ≤ if w V.output then 1 else 0
    split <;> simp
  apply Matrix.PosSemidef.nonneg
  simpa only [Verifier.acceptanceOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
    hp.conjTranspose_mul_mul_same (V.unitary * V.ancillaZero)

private lemma power_bounds (V : Verifier Gq) (hV : V.acceptanceOperator ≤ 1) (d : ℕ)
    (z : V.Proof) :
    1 ≤ ((1 + V.acceptanceOperator) ^ d) z z ∧
      ((1 + V.acceptanceOperator) ^ d) z z ≤ Complex.ofReal ((2 : ℝ) ^ d) := by
  let A := 1 + V.acceptanceOperator
  have h1 : 1 ≤ A := le_add_of_nonneg_right (acceptance_nonneg V)
  have h0 : 0 ≤ A := zero_le_one.trans h1
  have hsa := h0.isSelfAdjoint
  have h2 : A ≤ algebraMap ℝ (Matrix V.Proof V.Proof ℂ) 2 := by
    simpa only [map_ofNat, one_add_one_eq_two] using add_le_add_right hV 1
  have hl : 1 ≤ A ^ d := by
    simpa only [pow_zero] using CStarAlgebra.pow_monotone h1 (Nat.zero_le d)
  have hu : A ^ d ≤ algebraMap ℝ (Matrix V.Proof V.Proof ℂ) (2 ^ d) := by
    rw [← cfc_pow_id (R := ℝ) A d]
    refine cfc_le_algebraMap _ _ _ ?_ (by fun_prop) hsa
    intro r hr
    exact pow_le_pow_left₀ (spectrum_nonneg_of_nonneg h0 hr)
      ((le_algebraMap_iff_spectrum_le hsa).mp h2 r hr) d
  constructor
  · have hd := (Matrix.le_iff.mp hl).diag_nonneg (i := z)
    simpa [Matrix.sub_apply, sub_nonneg] using hd
  · have hd := (Matrix.le_iff.mp hu).diag_nonneg (i := z)
    simp only [Matrix.sub_apply, sub_nonneg, Matrix.algebraMap_matrix_apply, if_true,
      eq_self, RCLike.algebraMap_eq_ofReal] at hd
    exact hd

private lemma integer_diagonal (V : Verifier Gq) (d : ℕ) (z : V.Proof)
    (hV : V.acceptanceOperator ≤ 1) :
    ∃ N : ℤ, 1 ≤ N ∧ N ≤ 2 ^ ((hadamardCount V.gates + 1) * d) ∧
      (2 : ℂ) ^ (hadamardCount V.gates * d) * ((1 + V.acceptanceOperator) ^ d) z z = N := by
  let h := hadamardCount V.gates
  let a := ((1 + V.acceptanceOperator) ^ d) z z
  obtain ⟨w, hw⟩ := power_entries V d z z
  change (w : ℂ) = (2 : ℂ) ^ (h * d) * a at hw
  obtain ⟨hl, hu⟩ := power_bounds V hV d z
  have hl' : 1 ≤ a.re := (Complex.le_def.mp hl).1
  have hu' : a.re ≤ (2 : ℝ) ^ d := (Complex.le_def.mp hu).1
  have hi : a.im = 0 := (Complex.le_def.mp hl).2.symm
  have hr : (w.re : ℝ) = 2 ^ (h * d) * a.re := by
    rw [GaussianInt.intCast_re, hw, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
  have hs : (1 : ℝ) ≤ 2 ^ (h * d) := one_le_pow₀ (by norm_num)
  refine ⟨w.re, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℝ) ≤ w.re by rw [hr]; exact one_le_mul_of_one_le_of_one_le hs hl')
  · have hbound : (w.re : ℝ) ≤ 2 ^ ((h + 1) * d) := by
      rw [hr, Nat.add_mul, one_mul, pow_add]
      exact mul_le_mul_of_nonneg_left hu' (by positivity)
    exact_mod_cast hbound
  · change (2 : ℂ) ^ (h * d) * a = (w.re : ℂ)
    apply Complex.ext
    · simpa only [← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow, Complex.re_ofReal_mul,
        Complex.intCast_re] using hr.symm
    · simp only [← Complex.ofReal_ofNat 2, ← Complex.ofReal_pow, Complex.im_ofReal_mul,
        hi, mul_zero, Complex.intCast_im]

end AcceptanceArithmetic

theorem solution (V : Verifier Gq) (d : ℕ) (z : V.Proof) :
    ∃ N : ℤ, 1 ≤ N ∧ N ≤ 2 ^ ((hadamardCount V.gates + 1) * d) ∧
      (2 : ℂ) ^ (hadamardCount V.gates * d) * ((1 + V.acceptanceOperator) ^ d) z z = N :=
  AcceptanceArithmetic.integer_diagonal V d z
    (Matrix.le_iff.mpr (CircuitProof.acceptance_complement_posSemidef V))
