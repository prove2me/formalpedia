-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.one_tmul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:59:35.426063+00:00
-- url     : https://prove2.me/submissions/b675f691-60d1-4bf6-b334-c0f6a99a88d0

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_59.hex_00.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_bc_iff
import Theorems.hex_f3.hex_86.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_one_tmul_eq_zero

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
theorem _root_.solution [Nontrivial Ks] (X : Submodule LL D) (d : D)
    (h : (1 : Ks) ⊗ₜ[LL] d ∈ X.baseChange Ks) : d ∈ X := by
  rw [mem_bc_iff, LinearMap.lTensor_tmul, Submodule.mkQ_apply] at h
  exact (Submodule.Quotient.mk_eq_zero X).mp (one_tmul_eq_zero _ h)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
