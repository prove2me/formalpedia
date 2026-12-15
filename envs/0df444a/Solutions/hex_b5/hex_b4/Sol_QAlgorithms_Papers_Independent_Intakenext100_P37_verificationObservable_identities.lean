-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P37.verificationObservable_identities
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:40:19.094199+00:00
-- url     : https://prove2.me/submissions/f2727861-8f31-423a-875e-db9a2798e83b

import Mathlib
import Definitions.hex_f8.hex_4a.Def_QAlgorithms_Papers_Independent_Intakenext100_P37

noncomputable section

open scoped Matrix BigOperators ComplexConjugate ComplexOrder ENNReal

open QAlgorithms QAlgorithms.Papers.Independent.Intakenext100.P37
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Dependency50.P24
  (Key IsPrivate xForm twist twistingMatrix associatedCCQ transposeSecond transposeBob partyCut)

attribute [local instance] Classical.propDecidable Classical.decEq

namespace VerObsAux

theorem twist_unitary {a b : ℕ} (U : Key 2 → Matrix.unitaryGroup (Fin a × Fin b) ℂ) :
    (twistingMatrix U)ᴴ * twistingMatrix U = 1 := by
  ext ⟨k, s⟩ ⟨k', t⟩
  have hU : ∀ k, ((U k : Op (Fin a × Fin b))ᴴ * (U k : Op (Fin a × Fin b))) = 1 :=
    fun k => Matrix.UnitaryGroup.star_mul_self (U k)
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, twistingMatrix]
  by_cases hk : k = k'
  · subst hk
    simp only [Matrix.one_apply, Prod.mk.injEq, true_and]
    rw [Finset.sum_eq_single k (fun _ _ h => by simp [h]) (by simp)]
    simp only [if_true]
    have := congrFun (congrFun (hU k) s) t
    rw [Matrix.mul_apply] at this
    simpa [Matrix.one_apply] using this
  · rw [Matrix.one_apply, if_neg (by simp [hk])]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ => ?_
    by_cases h1 : x = k
    · subst h1; simp [hk]
    · simp [h1]

theorem diag_comm {a b : ℕ} (U : Key 2 → Matrix.unitaryGroup (Fin a × Fin b) ℂ)
    (d : Key 2 → ℂ) :
    Matrix.kronecker (Matrix.diagonal d) (1 : Op (Fin a × Fin b)) * twistingMatrix U =
      twistingMatrix U * Matrix.kronecker (Matrix.diagonal d) (1 : Op (Fin a × Fin b)) := by
  ext ⟨k, s⟩ ⟨k', t⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type (f := fun x : Key 2 × (Fin a × Fin b) => _),
    twistingMatrix, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  simp [ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']
  split_ifs with h
  · subst h; ring
  · rfl

theorem phys_diag {a b : ℕ} (U : Key 2 → Matrix.unitaryGroup (Fin a × Fin b) ℂ)
    (d : Key 2 → ℂ) :
    physicalObservable U (Matrix.diagonal d) =
      Matrix.kronecker (Matrix.diagonal d) (1 : Op (Fin a × Fin b)) := by
  rw [physicalObservable, Matrix.mul_assoc, diag_comm, ← Matrix.mul_assoc, twist_unitary,
    Matrix.one_mul]

theorem trace_kron_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (O : Matrix α α ℂ) (σ : Matrix (α × β) (α × β) ℂ) :
    (Matrix.kronecker O (1 : Matrix β β ℂ) * σ).trace = (O * traceRight σ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceRight, Matrix.of_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (f := fun x : α × β => _)]
  simp [mul_ite, ite_mul, Finset.sum_ite_eq]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_comm

theorem phys_trace {a b : ℕ} (U : Key 2 → Matrix.unitaryGroup (Fin a × Fin b) ℂ)
    (O : Op (Key 2)) (rho : Op (Key 2 × (Fin a × Fin b))) :
    (physicalObservable U O * rho).trace =
      (Matrix.kronecker O (1 : Op (Fin a × Fin b)) * twist U rho).trace := by
  rw [physicalObservable, twist]
  rw [show (twistingMatrix U)ᴴ * Matrix.kronecker O 1 * twistingMatrix U * rho =
      (twistingMatrix U)ᴴ * (Matrix.kronecker O 1 * twistingMatrix U * rho) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem inv_s2_sq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem inv_s2_pow : ((Real.sqrt 2 : ℂ))⁻¹ ^ 2 = 1 / 2 := by rw [sq, inv_s2_sq]

def kx (odd : Bool) : Key 2 := (0, if odd then 1 else 0)
def ky (odd : Bool) : Key 2 := (1, if odd then 0 else 1)

theorem realCoherence_eq (odd : Bool) :
    realCoherence odd = Matrix.single (kx odd) (ky odd) 1 + Matrix.single (ky odd) (kx odd) 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  cases odd <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [realCoherence, pairKet, pureDensity, Matrix.single, kx, ky, inv_s2_sq] <;> ring

theorem imagCoherence_eq (odd : Bool) :
    imagCoherence odd = Complex.I • Matrix.single (kx odd) (ky odd) 1 -
      Complex.I • Matrix.single (ky odd) (kx odd) 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  cases odd <;> fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [imagCoherence, pairKet, pureDensity, Matrix.single, kx, ky, inv_s2_sq] <;>
    ring_nf <;> simp only [inv_s2_pow] <;> ring

theorem single_eq_diagonal (k : Key 2) :
    (Matrix.single k k 1 : Op (Key 2)) = Matrix.diagonal (fun j => if j = k then 1 else 0) := by
  ext i j
  by_cases h1 : i = k <;> by_cases h2 : j = k <;> simp_all [Matrix.single, Matrix.diagonal] <;> aesop

theorem trace_single_mul (x y : Key 2) (M : Op (Key 2)) :
    (Matrix.single x y (1 : ℂ) * M).trace = M y x := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single, ite_and]

theorem traceRight_herm {α β : Type*} [Fintype β] (T : Matrix (α × β) (α × β) ℂ)
    (hT : T.IsHermitian) (i j : α) : star (traceRight T i j) = traceRight T j i := by
  simp only [traceRight, Matrix.of_apply, star_sum]
  exact Finset.sum_congr rfl fun h _ => hT.apply (j, h) (i, h)

theorem twist_herm {a b : ℕ} (U : Key 2 → Matrix.unitaryGroup (Fin a × Fin b) ℂ)
    (rho : Op (Key 2 × (Fin a × Fin b))) (hrho : rho.IsHermitian) :
    (twist U rho).IsHermitian :=
  Matrix.isHermitian_mul_mul_conjTranspose _ hrho

end VerObsAux

open VerObsAux in
theorem solution {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (rho : Op (Key 2 × (Fin a × Fin b))) (hrho : IsDensityMatrix rho)
    (U : Key 2 → Matrix.unitaryGroup (Fin a × Fin b) ℂ) :
    physicalObservable U (Matrix.diagonal (fun k : Key 2 => if k.1 = k.2 then (1 : ℂ) else -1)) = Matrix.kronecker (Matrix.diagonal (fun k : Key 2 => if k.1 = k.2 then (1 : ℂ) else -1)) (1 : Op (Fin a × Fin b)) ∧
    (∀ i : Fin 5,
      (physicalObservable U (keyObservable i) * rho).trace =
        (Matrix.kronecker (keyObservable i) (1 : Op (Fin a × Fin b)) * twist U rho).trace ∧
      (Matrix.kronecker (keyObservable i) (1 : Op (Fin a × Fin b)) * twist U rho).trace =
        (keyObservable i * traceRight (twist U rho)).trace ∧
      (keyObservable i * traceRight (twist U rho)).trace =
        (keyObservable i * traceRight (twist U rho)).trace) ∧
    (∀ k : Key 2,
      physicalObservable U (Matrix.single k k 1) =
        Matrix.kronecker (Matrix.single k k 1) (1 : Op (Fin a × Fin b)) ∧
      (physicalObservable U (Matrix.single k k 1) * rho).trace = traceRight (twist U rho) k k) ∧
    (∀ odd : Bool,
      (physicalObservable U (realCoherence odd) * rho).trace.re =
        2 * (traceRight (twist U rho) (0, if odd then 1 else 0) (1, if odd then 0 else 1)).re ∧
      (physicalObservable U (imagCoherence odd) * rho).trace.re =
        2 * (traceRight (twist U rho) (0, if odd then 1 else 0) (1, if odd then 0 else 1)).im) := by
  refine ⟨phys_diag U _, fun i => ⟨phys_trace U _ rho, trace_kron_one _ _, rfl⟩, fun k => ?_,
    fun odd => ?_⟩
  · have h := single_eq_diagonal k
    refine ⟨?_, ?_⟩
    · rw [h]; exact phys_diag U _
    · rw [phys_trace, trace_kron_one, trace_single_mul]
  · have hσ := traceRight_herm _ (twist_herm U rho hrho.1.isHermitian) (kx odd) (ky odd)
    refine ⟨?_, ?_⟩
    · rw [phys_trace, trace_kron_one, realCoherence_eq, Matrix.add_mul, Matrix.trace_add,
        trace_single_mul, trace_single_mul, ← hσ]
      simp [kx, ky]; ring
    · rw [phys_trace, trace_kron_one, imagCoherence_eq, Matrix.sub_mul, Matrix.trace_sub,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
        trace_single_mul, trace_single_mul, ← hσ]
      simp [kx, ky]; ring
