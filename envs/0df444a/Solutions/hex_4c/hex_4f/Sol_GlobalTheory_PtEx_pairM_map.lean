-- Prove2me | solution 1 for GlobalTheory.PtEx.pairM_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:34:20.324292+00:00
-- url     : https://prove2.me/submissions/16abc25e-3017-4f45-845d-734c62c0a40e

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
open scoped ComplexOrder
variable {n r p : ℕ}
variable {σ : E →+* E} {J : Matrix (Fin n) (Fin n) E} {T T' : E} {P P' : Matrix (Fin n) (Fin (r + 1)) E}
  {τ : E →+* ℂ}
theorem solution (hτ : ∀ x, τ (σ x) = starRingEnd ℂ (τ x)) :
    pairM (starRingEnd ℂ) (J.map τ) (P'.map τ) (P.map τ) = (pairM σ J P' P).map τ := by
  rw [pairM, pairM, Matrix.map_mul, Matrix.map_mul]
  congr 2
  ext i j
  simp [cT, hτ]
