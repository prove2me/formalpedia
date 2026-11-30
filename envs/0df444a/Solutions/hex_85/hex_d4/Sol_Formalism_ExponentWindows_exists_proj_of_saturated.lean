-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_proj_of_saturated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T22:04:34.463619+00:00
-- url     : https://prove2.me/submissions/28a4ff0f-b0ab-4381-847f-0f4f6eb3319f

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_80.hex_89.Thm_Formalism_ExponentWindows_noZeroSMulDivisors_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (V : Submodule O (Fin r → O))
    (hV : Saturated ϖ V) :
    ∃ f : (Fin r → O) →ₗ[O] (Fin r → O), (∀ v ∈ V, f v = 0) ∧ (∀ v, v - f v ∈ V) := by
  haveI := noZeroSMulDivisors_quot ϖ hϖ V hV
  haveI : Module.Free O ((Fin r → O) ⧸ V) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property V.mkQ (LinearMap.id) (Submodule.mkQ_surjective V)
  refine ⟨s ∘ₗ V.mkQ, fun v hv => ?_, fun v => ?_⟩
  · rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero V).mpr hv, map_zero]
  · rw [← Submodule.Quotient.mk_eq_zero V, Submodule.Quotient.mk_sub]
    have h1 := LinearMap.congr_fun hs (Submodule.Quotient.mk v)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Submodule.mkQ_apply] at h1 ⊢
    rw [h1, sub_self]
end Formalism.ExponentWindows
