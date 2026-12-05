-- Prove2me | solution 1 for GlobalTheory.PtEx.TF_mul_strict
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:12:38.034759+00:00
-- url     : https://prove2.me/submissions/efdd7f9a-c917-4db2-ac6b-661f3a6f2191

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.IntTerm
open GlobalTheory GlobalTheory.PtEx
variable {E : Type} [Field E]
variable {σ : E →+* E} {n r : ℕ} {J : Matrix (Fin n) (Fin n) E} {T T' : E}
  {P P' : Matrix (Fin n) (Fin (r + 1)) E} {Z A A' : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
theorem solution (hA : IsStrict A) : TF r T * A = 0 ∧ cT σ A * TF r T = 0 := by
  constructor
  · ext i j
    by_cases h : i = Fin.last r <;> simp [TF, h, hA _ _ (Fin.le_last _)]
  · ext i j
    by_cases h : j = Fin.last r <;> simp [TF, cT, h, hA _ _ (Fin.le_last _)]
