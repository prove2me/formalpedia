-- Prove2me | solution 1 for GlobalTheory.ShortDet.card_le_of_det_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:20:25.390018+00:00
-- url     : https://prove2.me/submissions/11910a41-83db-49a3-9d82-d0eb58954a3c

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsSupLatticeSplitOverComponents
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OneMemSecAndSecInfEqBot
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_c5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeOfDetEqZero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ShortDet
open Polynomial
theorem _root_.solution {Ω S : Type} [Field Ω] [CharZero Ω] [Fintype S] [DecidableEq S] (A B : Matrix S S Ω) {a : Ω}
    (ha : (A + a • B).det ≠ 0) (T : Finset ℕ) (hT : ∀ n ∈ T, (A + (n : Ω) • B).det = 0) : T.card ≤ Fintype.card S := by
  classical
  set P : Polynomial Ω := Matrix.det ((Polynomial.X : Polynomial Ω) • B.map Polynomial.C + A.map Polynomial.C) with hP
  have heval : ∀ x : Ω, P.eval x = (A + x • B).det := by
    intro x
    rw [hP, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Polynomial.coe_evalRingHom, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    ring
  have hP0 : P ≠ 0 := by
    intro h0; apply ha; rw [← heval, h0, Polynomial.eval_zero]
  have hdeg : P.natDegree ≤ Fintype.card S := Polynomial.natDegree_det_X_add_C_le B A
  have hsub : T.image (fun n : ℕ => (n : Ω)) ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot, heval]
    exact hT n hn
  calc T.card = (T.image (fun n : ℕ => (n : Ω))).card := (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ _ := hdeg
