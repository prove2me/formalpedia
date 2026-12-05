-- Prove2me | solution 1 for GlobalTheory.CongConj.conj_imp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:38:05.17255+00:00
-- url     : https://prove2.me/submissions/d9242197-2de9-4210-8003-b0c6d1eb09de

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_07.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalCongruenceGLConjMaxCompactIff
import Theorems.hex_d0.hex_a4.Thm_GlobalTheory_CongConj_v_le_one_of_mem_KGL
import Theorems.hex_2e.hex_c9.Thm_GlobalTheory_CongConj_v_mul_left_le
import Theorems.hex_b8.hex_f3.Thm_GlobalTheory_CongConj_v_mul_right_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CongConj
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {m : ℕ}
theorem solution (k : ℕ) {c N : GLw m w} (hc : c ∈ GlobalTheory.LFun.KGL w m)
    (hN : N ∈ GlobalTheory.LFun.KGL w m ∧ ∀ i j, Valued.v (N.val i j - (1 : Matrix (Fin m) (Fin m) (w.adicCompletion E)) i j) ≤
      WithZero.exp (-(k : ℤ))) :
    c⁻¹ * N * c ∈ GlobalTheory.LFun.KGL w m ∧ ∀ i j, Valued.v ((c⁻¹ * N * c).val i j -
      (1 : Matrix (Fin m) (Fin m) (w.adicCompletion E)) i j) ≤ WithZero.exp (-(k : ℤ)) := by
  refine ⟨mul_mem (mul_mem (inv_mem hc) hN.1) hc, fun i j => ?_⟩
  have hid : (c⁻¹ * N * c).val - 1 = (c⁻¹).val * (N.val - 1) * c.val := by
    have h1 : (c⁻¹).val * c.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    simp only [Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1]
  have := v_mul_right_le (v_mul_left_le (B := N.val - 1) (v_le_one_of_mem_KGL (inv_mem hc)) (fun a b => by
    rw [Matrix.sub_apply]; exact hN.2 a b)) (v_le_one_of_mem_KGL hc) i j
  rw [← hid, Matrix.sub_apply] at this
  exact this
