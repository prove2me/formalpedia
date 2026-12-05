-- Prove2me | solution 1 for GlobalTheory.KFixIrr.LowMinor.fockAct1_Eab_wit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:22:55.248506+00:00
-- url     : https://prove2.me/submissions/0f7baf3e-14c1-4985-8bd6-4eafaf4d4c51

import Mathlib
import Definitions.hex_10.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TprodMemTensSpan
import Definitions.hex_18.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormExists
import Definitions.hex_0c.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonzeroEquivariantPairingHasForm
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Definitions.hex_2c.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockFirstActionMatrixUnitEq
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LowestDegreeComponentNonzero
import Theorems.hex_43.hex_c6.Thm_GlobalTheory_FockSplit_fockAct1_Eab_mul
import Theorems.hex_91.hex_4c.Thm_GlobalTheory_KFixIrr_LowMinor_fockAct1_detR_pow
import Theorems.hex_d5.hex_7b.Thm_GlobalTheory_KFixIrr_LowMinor_fockAct1_detS_pow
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
theorem solution (h : P ≤ R) (h' : Q ≤ S) (k k' : ℕ) (x : ℚ) (hk : x - cPair R S = k)
    (hk' : x + cPair R S = k') (i j : Ix P Q) (hij : sameBlock i j) :
    fockAct1 P Q R S (Eab i j) (wit P Q R S h h' k k') = (if i = j then (x : ℂ) else 0) • wit P Q R S h h' k k' := by
  unfold wit
  rw [fockAct1_Eab_mul, fockAct1_detR_pow h k i j hij, fockAct1_detS_pow h' k' i j hij, map_smul, map_smul,
    smul_mul_assoc, mul_smul_comm, ← add_smul]
  congr 1
  have hx1 : (x : ℂ) = (k : ℂ) + ((R : ℂ) - (S : ℂ)) / 2 := by
    have : x = (k : ℚ) + ((R : ℚ) - (S : ℚ)) / 2 := by rw [← hk, cPair]; ring
    rw [this]; push_cast; ring
  have hx2 : (x : ℂ) = (k' : ℂ) - ((R : ℂ) - (S : ℂ)) / 2 := by
    have : x = (k' : ℚ) - ((R : ℚ) - (S : ℚ)) / 2 := by rw [← hk', cPair]; ring
    rw [this]; push_cast; ring
  split_ifs with e
  · subst e
    rcases i with a | b
    · simp only [Sum.elim_inl, hx1]; ring
    · simp only [Sum.elim_inr, hx2]; ring
  · simp
