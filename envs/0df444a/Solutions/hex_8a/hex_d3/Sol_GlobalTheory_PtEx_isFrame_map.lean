-- Prove2me | solution 1 for GlobalTheory.PtEx.isFrame_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:50:34.743705+00:00
-- url     : https://prove2.me/submissions/634e3c5b-0de3-436d-af08-fb03b6518daf

import Mathlib
import Definitions.hex_3f.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GqPtOfNeZeroIff
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_6e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfSignature
import Theorems.hex_4c.hex_4f.Thm_GlobalTheory_PtEx_pairM_map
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
theorem solution (hτ : ∀ x, τ (σ x) = starRingEnd ℂ (τ x)) (hP : IsFrame σ J T P) :
    IsFrame (starRingEnd ℂ) (J.map τ) (τ T) (P.map τ) := by
  obtain ⟨⟨L, hL⟩, h⟩ := hP
  refine ⟨⟨L.map τ, by rw [← Matrix.map_mul, hL, Matrix.map_one _ (map_zero τ) (map_one τ)]⟩, ?_⟩
  rw [pairM_map hτ, h]
  ext i j
  simp [TF, Matrix.diagonal_apply, apply_ite τ]
