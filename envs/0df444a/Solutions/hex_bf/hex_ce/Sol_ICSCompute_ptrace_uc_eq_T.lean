-- Prove2me | solution 1 for ICSCompute.ptrace_uc_eq_T
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:56:41.856205+00:00
-- url     : https://prove2.me/submissions/76ab0df1-8720-4e13-bba7-3acd5ad09dfd

import Mathlib
import Definitions.hex_99.hex_e2.Def_ICSCompute_ptraceR
import Definitions.hex_2f.hex_b6.Def_ICSCompute_Tmat

namespace ICSCompute

namespace PTProof

open QAlgorithms

theorem ptrace_uc_eq_T {n : ℕ} (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n)
    (y : Qubits n) :
    Matrix.mulVec (ptraceR (UCmat U h)) (Pi.single y 1) = ∑ x : Qubits n, (fun q => UCmat U h (x, q) (x, y)) ∧
      ∑ x : Qubits n, (fun q => UCmat U h (x, q) (x, y)) =
        ∑ x : Qubits n, Ux U h x x y • (Pi.single x 1 : Qubits n → ℂ) ∧
      ∑ x : Qubits n, Ux U h x x y • (Pi.single x 1 : Qubits n → ℂ) = Matrix.mulVec (Tmat U h) (Pi.single y 1) := by
  refine ⟨?_, ?_, ?_⟩
  · funext q
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, ptraceR, Finset.sum_apply]
  · funext q
    simp [Finset.sum_apply, UCmat, Pi.single_apply, eq_comm]
  · funext q
    have hb : ∀ x z, star (bvec U h x z) = Ux U h x x z := by
      intro x z
      simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.conjTranspose_apply]
    simp [Finset.sum_apply, Pi.single_apply, Tmat, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.vecMulVec_apply, hb]

end PTProof

end ICSCompute

open ICSCompute QAlgorithms in
theorem solution {n : ℕ} (U : Fin n → Bool → Matrix Bool Bool ℂ) (h : Qubits n → Qubits n)
    (y : Qubits n) :
    Matrix.mulVec (ptraceR (UCmat U h)) (Pi.single y 1) = ∑ x : Qubits n, (fun q => UCmat U h (x, q) (x, y)) ∧
      ∑ x : Qubits n, (fun q => UCmat U h (x, q) (x, y)) =
        ∑ x : Qubits n, Ux U h x x y • (Pi.single x 1 : Qubits n → ℂ) ∧
      ∑ x : Qubits n, Ux U h x x y • (Pi.single x 1 : Qubits n → ℂ) = Matrix.mulVec (Tmat U h) (Pi.single y 1) :=
  PTProof.ptrace_uc_eq_T U h y

#print axioms solution
