-- Prove2me | solution 1 for IsotropicSpin.eq_14
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T04:27:22.243374+00:00
-- url     : https://prove2.me/submissions/f06c2b6f-662c-4232-ab92-c55e84136cf0

import Mathlib
import Definitions.hex_18.hex_e6.Def_WHAdditivity_Renyi_Model
import Definitions.hex_79.hex_5e.Def_IsotropicSpin_spinOne
import Definitions.hex_d7.hex_07.Def_IsotropicSpin_isotropicChannel
namespace IsotropicSpin

open scoped Matrix MatrixOrder ComplexOrder
set_option maxHeartbeats 1000000

/-- **The lower bound `S[Λ₁] ≥ log 2` (14)**, Alicki, arXiv:quant-ph/0402080v1, eq. (14), p. 2: for
every density matrix `ρ` on `ℂ³`, `S(Λ₁(ρ)) ≥ log 2`.

**Formalization Note** The bound on the infimum `S[Λ₁]` of (1) is stated pointwise for every
density matrix (positive semidefinite, trace one), which covers both forms of (1) since every
`|φ⟩⟨φ|` is a density matrix. `S` is the von Neumann entropy of the published bundle
`WHAdditivity.Renyi` (natural logarithm). -/
theorem _root_.solution (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : WHAdditivity.Renyi.IsDensity ρ) :
    Real.log 2 ≤ WHAdditivity.Renyi.vonNeumannEntropy (isotropicChannel 1 spinOne ρ) := by
  classical
  let U : Matrix (Fin 3) (Fin 3) ℂ := fun i j => if i.val+j.val=2 then (if i=1 then -1 else 1) else 0
  let B := U * ρᵀ * Uᴴ
  let A := isotropicChannel 1 spinOne ρ
  have hB : B.PosSemidef := hρ.1.transpose.mul_mul_conjTranspose_same U
  have hu : Uᴴ * U = 1 := by ext i j; simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.conjTranspose_apply]; fin_cases i <;> fin_cases j <;> norm_num [U,Matrix.one_apply,show (2 : Fin 3) ≠ 1 by decide]
  have trB : B.trace = 1 := by dsimp only [B]; rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,hu,one_mul,Matrix.trace_transpose,hρ.2]
  have az : ((Real.sqrt 2 : ℂ)⁻¹)^2 = 1/2 := by rw [inv_pow,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]; norm_num
  have trρ : ρ 0 0 + ρ 1 1 + ρ 2 2 = 1 := by simpa [Matrix.trace,Fin.sum_univ_three,add_assoc] using hρ.2
  have formula : A = (1/2 : ℝ) • (1 - B) := by
    ext i j
    simp only [A,isotropicChannel,B,Fin.sum_univ_three,Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> norm_num [spinOne,U,Matrix.one_apply,Complex.real_smul,Matrix.cons_val_two,show (2 : Fin 3) ≠ 1 by decide] <;> ring_nf <;> try simp only [az,Complex.I_sq] <;> first | (ring_nf; done) | linear_combination trρ/2
    all_goals simp only [az,Complex.I_sq]; linear_combination trρ
  have sh (k : Fin 3) : (spinOne k)ᴴ = spinOne k := by
    ext i j; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp [spinOne,Matrix.conjTranspose_apply]
  have hA : A.PosSemidef := by
    have p (k : Fin 3) := hρ.1.mul_mul_conjTranspose_same (spinOne k)
    simp_rw [sh] at p
    simpa [A,isotropicChannel,Fin.sum_univ_three,add_assoc] using ((p 0).add ((p 1).add (p 2))).smul (show (0 : ℂ) ≤ ((1*(1+1):ℝ)⁻¹:ℝ) by rw [Complex.nonneg_iff]; norm_num)
  have trA : A.trace = 1 := by rw [formula,Matrix.trace_smul,Matrix.trace_sub,trB,Matrix.trace_one]; norm_num [Algebra.smul_def]
  have bd : A ≤ algebraMap ℝ _ (1/2) := by
    rw [←sub_nonneg,Matrix.nonneg_iff_posSemidef,formula,Algebra.algebraMap_eq_smul_one]
    rw [smul_sub,sub_sub_cancel]; exact hB.smul (show (0:ℝ) ≤ 1/2 by norm_num)
  let H := hA.isHermitian
  let d := H.eigenvalues
  have cap (i) : d i ≤ 1/2 := (le_algebraMap_iff_spectrum_le H.isSelfAdjoint).mp bd _ (H.eigenvalues_mem_spectrum_real i)
  have tot : ∑ i, d i = 1 := by
    have e := H.trace_eq_sum_eigenvalues; rw [trA] at e; simpa [d,Complex.re_sum] using congrArg Complex.re e.symm
  have term (i) : d i * Real.log 2 ≤ Real.negMulLog (d i) := by
    rcases (hA.eigenvalues_nonneg i).eq_or_lt with hi|hi
    · change 0 = d i at hi; simp [←hi,Real.negMulLog]
    · have l := Real.log_le_log hi (cap i); rw [one_div,Real.log_inv] at l
      exact (show d i * Real.log 2 ≤ -d i * Real.log (d i) by nlinarith [mul_nonneg hi.le (show 0 ≤ -Real.log (d i) - Real.log 2 by linarith)])
  have s := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => term i)
  rw [←Finset.sum_mul,tot,one_mul] at s
  change _ ≤ (cfc Real.negMulLog A).trace.re
  rw [H.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_comm,←Matrix.mul_assoc,Unitary.coe_star_mul_self,one_mul,Matrix.trace_diagonal]
  simpa [d,Complex.re_sum] using s

end IsotropicSpin
