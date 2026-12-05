-- Prove2me | solution 1 for GlobalTheory.CapFrame.frame_glRel
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:54:35.284244+00:00
-- url     : https://prove2.me/submissions/7f31c3c8-5234-40ee-91e5-b308f928bff6

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_0c.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QdetPolyMapMonic
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_88.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffMemSubmoduleOfComplexPolyValuesMemStatement
import Definitions.hex_fa.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuantumDetCentralCoeffsConj
import Theorems.hex_b0.hex_3a.Thm_GlobalTheory_CapFrame_single_mul_single_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.TorFin Formalism.REAL
open GlobalTheory GlobalTheory.CapFrame
variable {n : ℕ} {A : Type} [Ring A] [Algebra ℂ A]
theorem solution (ρ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] A) (hρ : IsLieRep ρ) (P P' : Matrix (Fin n) (Fin n) ℂ)
    (h : P * P' = 1) : GlRel (fun a b => ρ (P * Matrix.single a b 1 * P')) := by
  have h' : P' * P = 1 := mul_eq_one_comm.mp h
  intro a b c d
  rw [← hρ]
  have e : ∀ a b c d : Fin n, P * Matrix.single a b 1 * P' * (P * Matrix.single c d 1 * P') =
      P * (Matrix.single a b 1 * Matrix.single c d 1) * P' := by
    intro a b c d
    calc P * Matrix.single a b 1 * P' * (P * Matrix.single c d 1 * P')
        = P * Matrix.single a b 1 * (P' * P) * Matrix.single c d 1 * P' := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e, e, single_mul_single_one, single_mul_single_one]
  split_ifs <;> simp [eq_comm]
