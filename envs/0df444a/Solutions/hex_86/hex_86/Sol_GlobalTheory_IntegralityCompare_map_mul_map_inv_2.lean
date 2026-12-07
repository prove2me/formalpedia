-- Prove2me | solution 2 for GlobalTheory.IntegralityCompare.map_mul_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:41:33.127047+00:00
-- url     : https://prove2.me/submissions/fac612ae-e5bb-4612-a99c-0259787c269d

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AutomorphicFormFnInvIffTwistedSubstitutionMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntegralityCompare
open MvPolynomial Formalism.L2.Forms
theorem solution {E ι : Type} [Field E] {n : ℕ} (emb : ι → E →+* ℂ) (M : GL (Fin n) E) (τ : ι) :
    (M : Matrix (Fin n) (Fin n) E).map (emb τ) *
      ((M⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map (emb τ) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
