-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordProjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:54:41.5439+00:00
-- url     : https://prove2.me/submissions/fee5cd14-dfb4-443d-8922-11f846de34cf

import Mathlib
import Definitions.hex_06.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_IsOrdProjZeroOfIsNilpotent
import Definitions.hex_31.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_HidaCompleteRings_OrdBasic
import Theorems.hex_28.hex_3b.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_ordExists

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
    ∀ {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M] {I : Ideal R}, OrdAdm M I → ∀ (U : Module.End R M), (Module.Finite R M → Module.Finite R (ordPart U)) ∧ (Module.Projective R M → Module.Projective R (ordPart U)) := by
  intro R _ M _ _ I hM U
  obtain ⟨a1, a2, -, -⟩ := UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.ordExists hM U
  let p : M →ₗ[R] ordPart U := LinearMap.codRestrict _ (ordProj I U) fun x => a2.le ⟨x, rfl⟩
  have h2 : ∀ x : ordPart U, p x = x := by
    intro x
    obtain ⟨z, hz⟩ := a2.ge x.2
    refine Subtype.ext ?_
    show ordProj I U x = x
    rw [← hz]; exact LinearMap.congr_fun a1.idem.eq z
  refine ⟨fun _ => Module.Finite.of_surjective p fun x => ⟨x, h2 x⟩, fun _ => ?_⟩
  exact Module.Projective.of_split (ordPart U).subtype p (LinearMap.ext h2)
end UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite
