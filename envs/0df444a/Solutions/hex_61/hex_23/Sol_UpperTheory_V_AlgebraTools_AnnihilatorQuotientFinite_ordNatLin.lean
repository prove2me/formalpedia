-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNatLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:37:43.431042+00:00
-- url     : https://prove2.me/submissions/5b8cd9b7-4858-469c-822f-03be9af60f48

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_a5.hex_b5.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordNat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite TensorProduct
namespace UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
theorem _root_.solution :
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {N : Type*} [AddCommGroup N] [Module R N] {I : Ideal R} [IsHausdorff I N] {U e : Module.End R M} {U' e' : Module.End R N}, IsOrdProj I U e → IsOrdProj I U' e' → ∀ (f : M →ₗ[R] N), (∀ x, f (U x) = U' (f x)) → f ∘ₗ e = e' ∘ₗ f := by
  intro R _ M _ _ N _ _ I _ U e U' e' h h' f hf
  ext x
  exact UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordNat h h' f.toAddMonoidHom hf (fun k => ⟨k, fun y hy => map_mem_smul_top f _ hy⟩) x
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
