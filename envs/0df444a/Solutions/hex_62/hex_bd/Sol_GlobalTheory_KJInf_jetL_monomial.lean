-- Prove2me | solution 1 for GlobalTheory.KJInf.jetL_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:31:23.78116+00:00
-- url     : https://prove2.me/submissions/96c4cf23-9ee3-496e-956b-760ebab3cfb2

import Mathlib
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker
open GlobalTheory GlobalTheory.KJInf
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.KJInf
theorem _root_.solution (c : ι → ℂ) (G : VCx ι a b → ℂ) (m : ι × Fin b × Fin a →₀ ℕ) :
    jetL c G (monomial m 1) = jetC c G m := by
  unfold jetL
  have h := (basisMonomials (ι × Fin b × Fin a) ℂ).constr_basis ℂ (fun m => jetC c G m) m
  rwa [MvPolynomial.coe_basisMonomials] at h
end GlobalTheory.KJInf
