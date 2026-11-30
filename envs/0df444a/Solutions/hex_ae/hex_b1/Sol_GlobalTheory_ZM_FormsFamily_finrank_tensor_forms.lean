-- Prove2me | solution 1 for GlobalTheory.ZM.FormsFamily.finrank_tensor_forms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:13:00.661005+00:00
-- url     : https://prove2.me/submissions/baaf1d7d-ce7d-4277-b5fd-8d16a64f7500

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Definitions.hex_de.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EvalEqZeroOfMemVanIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Module
open Function (Injective)
open scoped TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FormsFamily
variable {R σ Hh : Type} [CommRing R]
namespace GlobalTheory.ZM.FormsFamily
theorem _root_.solution (K : Type) [Field K] [Algebra R K] (e : ℕ) :
    finrank K (K ⊗[R] homogeneousSubmodule σ R e) = Nat.card {m : σ →₀ ℕ | m.degree = e} :=
  Module.finrank_eq_nat_card_basis ((formsBasis R σ e).baseChange K)
end GlobalTheory.ZM.FormsFamily
