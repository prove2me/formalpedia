-- Prove2me | solution 1 for GlobalTheory.T.exists_types_idempotent_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:09:29.025656+00:00
-- url     : https://prove2.me/submissions/53937c63-c116-4b64-a3f4-9870b16cd078

import Mathlib
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficientsStatement
import Theorems.hex_f3.hex_d6.Thm_GlobalTheory_MemN_TypesInhab_exists_nTypes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (χ : Chi B.toPre) (nd : NData B.R B.host W.what₂) (A : NAut nd), IsEmpty nd.Loc → HasChi nd χ → (∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p) → (∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p) → (GoodChi B.toPre χ ∨ ((∀ μ, W.eOp μ = 0) ∧ ∀ μ j, W.eMt μ j = 0)) → ∃ T : NTypes A, T.IdempotentMatchesAction ∧ ∀ x, ∃ y : ↥B.LL0, B.embLL (y : B.LL) = T.e0.coeff x := by
  first | exact @GlobalTheory.MemN.TypesInhab.exists_nTypes | exact GlobalTheory.MemN.TypesInhab.exists_nTypes | (intros; apply GlobalTheory.MemN.TypesInhab.exists_nTypes <;> assumption)
end _root_.GlobalTheory.T
