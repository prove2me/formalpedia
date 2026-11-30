-- Prove2me | solution 1 for GlobalTheory.charZero_sections_of_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:56:19.516396+00:00
-- url     : https://prove2.me/submissions/cefe5e74-3d13-4078-a682-9d819d8fd997

import Mathlib
import Definitions.hex_57.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeEqBotOrMaximalIdealOfIsFieldAway
import Definitions.hex_91.hex_c3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_FiniteAlgebraLocalCompletion
import Definitions.hex_b3.hex_fa.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRatA
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing TensorProduct
open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace GlobalTheory
theorem _root_.solution {Z : Scheme.{0}} [IsIntegral Z] (π : Z ⟶ Spec (.of ℤ)) [Flat π]
    {V : Z.Opens} (hV : IsAffineOpen V) [Nonempty V] : CharZero Γ(Z, V) := by
  have h := HasRingHomProperty.appLE @Flat π inferInstance
    ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  have h' := (RingHom.Flat.of_bijective (f := (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    (Scheme.ΓSpecIso (.of ℤ)).symm.commRingCatIsoToRingEquiv.bijective).comp h
  have h'' : (algebraMap ℤ Γ(Z, V)).Flat := by
    convert h' using 1
    exact RingHom.ext_int _ _
  haveI := RingHom.flat_algebraMap_iff.mp h''
  refine ⟨fun a b hab => ?_⟩
  have := FaithfulSMul.algebraMap_injective ℤ Γ(Z, V) (a₁ := a) (a₂ := b) (by simpa using hab)
  exact_mod_cast this
end GlobalTheory
