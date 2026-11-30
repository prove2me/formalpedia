-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.tD_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:33:09.206255+00:00
-- url     : https://prove2.me/submissions/8ee08775-2614-4b66-a016-3df226e2798b

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_20.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_tmul
import Theorems.hex_bc.hex_54.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_smul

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
theorem _root_.solution (τ : Ks ≃ₐ[LL] Ks) (X : Submodule LL D) {v : Ks ⊗[LL] D}
    (hv : v ∈ X.baseChange Ks) : tD D τ v ∈ X.baseChange Ks := by
  have hv' := hv
  first
    | rw [Submodule.baseChange_eq_span] at hv'
    | unfold Submodule.baseChange at hv'
  refine Submodule.span_induction (p := fun w _ => tD D τ w ∈ X.baseChange Ks) ?_ ?_ ?_ ?_ hv'
  · rintro x ⟨y, hy, rfl⟩
    simp only [TensorProduct.mk_apply, tD_tmul, map_one]
    first
      | exact Submodule.tmul_mem_baseChange_of_mem _ hy
      | exact Submodule.subset_span ⟨y, hy, rfl⟩
  · simp only [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [tD_smul]
    exact Submodule.smul_mem _ _ hx
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
