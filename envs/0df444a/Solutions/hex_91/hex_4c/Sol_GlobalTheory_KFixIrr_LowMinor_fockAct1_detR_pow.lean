-- Prove2me | solution 1 for GlobalTheory.KFixIrr.LowMinor.fockAct1_detR_pow
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:20:36.175664+00:00
-- url     : https://prove2.me/submissions/137aaad7-4b42-4ed0-987f-7e0cde6d7991

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Theorems.hex_50.hex_21.Thm_GlobalTheory_CharPair_actR_apply
import Theorems.hex_db.hex_09.Thm_GlobalTheory_CharPair_actR_full
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair GlobalTheory.FockSplit
open GlobalTheory GlobalTheory.KFixIrr GlobalTheory.KFixIrr.LowMinor
variable {P Q R S : ℕ}
theorem solution (h : P ≤ R) (k : ℕ) (i j : Ix P Q) (hij : sameBlock i j) :
    fockAct1 P Q R 0 (Eab i j) (detR P Q R h ^ k) =
      (if i = j then Sum.elim (fun _ => (k : ℂ) + (R : ℂ) / 2) (fun _ => -((R : ℂ) / 2)) i else 0) •
        detR P Q R h ^ k := by
  have e1 : embR P Q R h k 1 = detR P Q R h ^ k := by simp [embR]
  have e2 : actR P Q R k (Eab i j) 1 =
      (if i = j then Sum.elim (fun _ => (k : ℂ) + (R : ℂ) / 2) (fun _ => -((R : ℂ) / 2)) i else 0) • 1 := by
    rw [actR_apply]
    simp only [Eab, Matrix.single_apply, ite_smul, one_smul, zero_smul, LinearMap.sum_apply]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp only [and_self, if_true]
    rcases i with a | b <;> rcases j with a' | b'
    · simp only [opR, derM, mulM, LinearMap.add_apply, LinearMap.sum_apply, Module.End.mul_apply, Derivation.map_one_eq_zero]
      simp only [Sum.inl.injEq]
      split_ifs <;> simp
    · exact absurd hij (by simp [sameBlock])
    · exact absurd hij (by simp [sameBlock])
    · simp only [opR, derM, mulM, Sum.inr.injEq]
      split_ifs <;> simp
  rw [← e1, actR_full, e2, map_smul, e1]
