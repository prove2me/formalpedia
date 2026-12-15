-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P77.posttest_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:28:11.81148+00:00
-- url     : https://prove2.me/submissions/33482d18-56e6-48b0-8085-bd948bf46d24

import Definitions.hex_fa.hex_d2.Def_QAlgorithms_Papers_Independent_Intakenext100_P77

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder
open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P77
open QAlgorithms.Papers.Independent.Dependency50.P47 (Law)
open QAlgorithms.Papers.Independent.Information100.P04 (Measurement)
open QAlgorithms.Papers.Independent.Information100.P27 (shannon)
open QAlgorithms.Papers.Independent.Information100.P39 (pushLaw)
open QAlgorithms.Papers.Independent.Support50.P16 (trivialMeasurement)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace H24

theorem append_add {n m : ℕ} (a c : Qubits n) (b d : Qubits m) :
    (Fin.append a b + Fin.append c d : Qubits (n + m)) = Fin.append (a + c) (b + d) := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun i => ?_) x <;> simp

theorem add_self_q {n : ℕ} (a : Qubits n) : a + a = 0 := by
  funext x; show a x + a x = false; cases a x <;> rfl

theorem dotBits_append {n m : ℕ} (a c : Qubits n) (b d : Qubits m) :
    dotBits (Fin.append a b) (Fin.append c d) = dotBits a c + dotBits b d := by
  simp [dotBits, Fin.sum_univ_add]

theorem character_append {n m : ℕ} (a c : Qubits n) (b d : Qubits m) :
    character (Fin.append a b) (Fin.append c d) = character a c * character b d := by
  simp only [character, dotBits_append]
  have h1 : (false + false : Bool) = false := rfl
  have h2 : (false + true : Bool) = true := rfl
  have h3 : (true + false : Bool) = true := rfl
  have h4 : (true + true : Bool) = false := rfl
  cases dotBits a c <;> cases dotBits b d <;> simp [h1, h2, h3, h4]

theorem norm_sym {N : ℕ} {Q : Type} [Fintype Q] (E : Probes N Q) (i j : Qubits N) :
    ‖coherentBitSymmetrize E i j‖ ^ 2 =
      ((2 : ℝ) ^ N)⁻¹ * ∑ z : Qubits N, ‖E (i + z) (j + z)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [coherentBitSymmetrize]
  have hc : ‖character (i + j) z‖ = 1 := by
    unfold character; split_ifs <;> simp
  rw [norm_mul, norm_mul, hc, mul_one, mul_pow]
  congr 1
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity)]

theorem testProb_indep {n : ℕ} {Q : Type} [Fintype Q] (E : Probes (n + n) Q)
    (iT jT iI kI : Qubits n) :
    testProbability (coherentBitSymmetrize E) iT jT iI =
      testProbability (coherentBitSymmetrize E) iT jT kI := by
  unfold testProbability
  simp only [norm_sym, ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_product', ← Finset.sum_product']
  refine Fintype.sum_equiv (Equiv.addRight ((iI + kI, Fin.append 0 (iI + kI)) :
    Qubits n × Qubits (n + n))) _ _ fun x => ?_
  obtain ⟨jI, z⟩ := x
  simp only [Equiv.coe_addRight, Prod.mk_add_mk]
  have h1 : Fin.append iT kI + (z + Fin.append 0 (iI + kI)) = Fin.append iT iI + z := by
    rw [add_comm z, ← add_assoc, append_add]
    have e : kI + (iI + kI) = iI := by
      rw [add_comm iI kI, ← add_assoc, add_self_q, zero_add]
    rw [add_zero, e]
  have h2 : Fin.append jT (jI + (iI + kI)) + (z + Fin.append 0 (iI + kI)) = Fin.append jT jI + z := by
    rw [add_comm z, ← add_assoc, append_add]
    have e : jI + (iI + kI) + (iI + kI) = jI := by
      rw [add_assoc, add_self_q, add_zero]
    rw [add_zero, e]
  rw [h1, h2]

end H24

theorem solution {n d : ℕ} (hn : 1 ≤ n)
    (U : Matrix.unitaryGroup (Fin d × Qubits (n + n)) ℂ) (e0 : Fin d)
    (iT jT : Qubits n) :
    (∀ iI kI, testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT iI =
      testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT kI) ∧
    (0 < testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT (fun _ => false) →
      (∀ iI, ∑ jI, ‖conditionedSymmetric U e0 iT jT iI jI‖ ^ 2 = 1) ∧
      ∀ iI jI mT mI q,
        conditionedSymmetric U e0 iT jT iI jI (Fin.append mT mI, q) =
          ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * character (iI + jI) mI *
            testOnlyConditioned U e0 iT jT (iI + mI) (jI + mI) (mT, q)) := by
  refine ⟨fun iI kI => H24.testProb_indep _ iT jT iI kI, fun hpos => ⟨fun iI => ?_, ?_⟩⟩
  · have h := H24.testProb_indep (attackProbes U e0) iT jT iI (fun _ => false)
    unfold conditionedSymmetric conditionOnTest
    simp only [norm_smul, mul_pow]
    rw [← Finset.mul_sum]
    change _ * testProbability (coherentBitSymmetrize (attackProbes U e0)) iT jT iI = 1
    rw [h, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · intro iI jI mT mI q
    unfold conditionedSymmetric conditionOnTest testOnlyConditioned
    simp only [PiLp.smul_apply, smul_eq_mul, coherentBitSymmetrize, H24.append_add,
      H24.character_append, attackProbes]
    have hs : ((Real.sqrt ((2 : ℝ) ^ (n + n)))⁻¹ : ℂ) =
        ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) := by
      rw [pow_add, Real.sqrt_mul_self (by positivity), ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by positivity)]
    rw [hs]
    ring
