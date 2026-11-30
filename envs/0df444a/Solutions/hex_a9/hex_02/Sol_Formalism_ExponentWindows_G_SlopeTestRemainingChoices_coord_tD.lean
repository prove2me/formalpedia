-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.coord_tD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:31:55.225443+00:00
-- url     : https://prove2.me/submissions/6e21b625-a51d-4026-8044-bde17a38bf7c

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution {ι : Type*} (b : Module.Basis ι LL D) (τ : Ks ≃ₐ[LL] Ks) (y : Ks ⊗[LL] D) (i : ι) :
    (Algebra.TensorProduct.basis Ks b).repr (tD D τ y) i =
      τ ((Algebra.TensorProduct.basis Ks b).repr y i) := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x d =>
    first
      | simp [tD, Algebra.TensorProduct.basis_repr_tmul]
      | simp [tD]
  | add y z hy hz => simp only [map_add, Finsupp.add_apply, hy, hz]
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
