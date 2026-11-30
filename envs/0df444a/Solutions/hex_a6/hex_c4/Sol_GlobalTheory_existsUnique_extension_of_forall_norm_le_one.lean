-- Prove2me | solution 1 for GlobalTheory.existsUnique_extension_of_forall_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:22:24.169423+00:00
-- url     : https://prove2.me/submissions/59f2cb15-4108-4a05-9b45-6bdcd6f63d1b

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_46.hex_2c.Thm_GlobalTheory_exists_germToFunctionField_eq_of_forall_norm_le_one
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
open IsLocalRing
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
local notation "genericPt(" p ", " K ", " y ")" =>
  Spec.map (CommRingCat.ofHom (algebraMap (integralClosure ℤ_[p] K) K)) ≫ y
variable {Z : Scheme.{0}} [IsIntegral Z] (π : Z ⟶ Spec (.of ℤ)) [Flat π] [LocallyOfFiniteType π]
include π
namespace GlobalTheory
theorem _root_.solution [IsNormalScheme Z] {U : Z.Opens}
    [Nonempty U] {φ : Γ(Z, U)}
    (h : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K] (y : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z)
      (hy : ⊤ ≤ (genericPt(p, K, y)) ⁻¹ᵁ U),
        ‖(((Scheme.ΓSpecIso (.of K)).hom ((genericPt(p, K, y)).appLE U ⊤ hy φ) : K) :
          PadicAlgCl p)‖ ≤ 1) :
    ∃! ψ : Γ(Z, ⊤), Z.presheaf.map (homOfLE le_top).op ψ = φ := by
  haveI : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
  obtain ⟨ψ, hψ⟩ := exists_germToFunctionField_eq_of_forall_norm_le_one π ⊤ (φ := φ)
    fun p _ K _ y hy _ => h p K y hy
  have e : Z.presheaf.map (homOfLE le_top).op ψ = φ :=
    Z.germToFunctionField_injective U
      ((Z.presheaf.germ_res_apply (homOfLE le_top) _ _ ψ).trans hψ)
  exact ⟨ψ, e, fun ψ' h' => map_injective_of_isIntegral Z (homOfLE le_top) (h'.trans e.symm)⟩
end GlobalTheory
