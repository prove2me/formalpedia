-- Prove2me | solution 1 for GlobalTheory.IntegralityCompare.map_mul_map_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:38:01.801221+00:00
-- url     : https://prove2.me/submissions/36787f02-ee96-45cd-a59f-bcf5a7341527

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
namespace GlobalTheory.IntegralityCompare
theorem _root_.solution {E ι : Type} [Field E] {n : ℕ} (emb : ι → E →+* ℂ) (M : GL (Fin n) E) (τ : ι) :
    (M : Matrix (Fin n) (Fin n) E).map (emb τ) *
      ((M⁻¹ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E).map (emb τ) = 1 := by
  rw [← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
end GlobalTheory.IntegralityCompare
