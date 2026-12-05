-- Prove2me | solution 1 for GlobalTheory.TorFin.TorusExp.exp_smul_idem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:41.717606+00:00
-- url     : https://prove2.me/submissions/3f34051d-89b1-4fdb-b4b2-527b9a7e9d10

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_24.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExponentialProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.TorusExp
variable {n : ℕ}
theorem solution {p : Matrix (Fin n) (Fin n) ℂ} (hp : p * p = p) (a : ℂ) :
    NormedSpace.exp (a • p) = 1 + (Complex.exp a - 1) • p := by
  letI : NormedRing (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) := Matrix.linftyOpNormedAlgebra
  letI : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  let f : ℂ × ℂ →+* Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun st => st.1 • p + st.2 • (1 - p)
      map_one' := by simp
      map_mul' := fun s t => by
        simp only [Prod.fst_mul, Prod.snd_mul, add_mul, mul_add, smul_mul_smul_comm, mul_sub, sub_mul, hp,
          mul_one, one_mul, sub_self, smul_zero, add_zero, zero_add, sub_sub_cancel, sub_zero]
      map_zero' := by simp
      map_add' := fun s t => by simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  have hf : Continuous f := by
    show Continuous fun st : ℂ × ℂ => st.1 • p + st.2 • (1 - p)
    fun_prop
  have h1 : f (a, 0) = a • p := by simp [f]
  have h2 := NormedSpace.map_exp f hf (a, 0)
  rw [h1] at h2
  refine Eq.trans h2.symm ?_
  have e1 : (NormedSpace.exp ((a, 0) : ℂ × ℂ)).1 = Complex.exp a := by rw [Prod.fst_exp, Complex.exp_eq_exp_ℂ]
  have e2 : (NormedSpace.exp ((a, 0) : ℂ × ℂ)).2 = 1 := by rw [Prod.snd_exp]; exact NormedSpace.exp_zero
  show (NormedSpace.exp ((a, 0) : ℂ × ℂ)).1 • p + (NormedSpace.exp ((a, 0) : ℂ × ℂ)).2 • (1 - p) = _
  rw [e1, e2, one_smul, sub_smul, one_smul]
  abel
