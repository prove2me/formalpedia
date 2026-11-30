-- Prove2me | solution 1 for GlobalTheory.exists_germToFunctionField_eq_of_frequently_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:48:28.291918+00:00
-- url     : https://prove2.me/submissions/3e2bbef3-1d05-4143-b425-26faa21724f1

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_59.hex_52.Thm_GlobalTheory_exists_germToFunctionField_eq_of_closedPoints
import Theorems.hex_05.hex_8e.Thm_GlobalTheory_jacobsonSpace_of_finiteType_over_int
import Theorems.hex_06.hex_04.Thm_GlobalTheory_exists_padic_point_scheme_one_lt_norm
import Theorems.hex_42.hex_a1.Thm_GlobalTheory_exists_prime_residueField_eq_zero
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
theorem _root_.solution {U : Z.Opens} [Nonempty U]
    (U' W : Z.Opens) [Nonempty U'] [Nonempty W]
    (hn : ∀ x ∈ W, x ∉ U → IsClosed ({x} : Set Z) → IsIntegrallyClosed (Z.presheaf.stalk x))
    {φ : Γ(Z, U)}
    (h : ∀ (p : ℕ) [Fact p.Prime] (K₀ : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K₀], ∃ (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      (_ : FiniteDimensional ℚ_[p] K), K₀ ≤ K ∧
      ∀ (y : Spec (.of (integralClosure ℤ_[p] K)) ⟶ Z) (hy : ⊤ ≤ (genericPt(p, K, y)) ⁻¹ᵁ U),
        y (closedPoint (integralClosure ℤ_[p] K)) ∈ W →
        y (closedPoint (integralClosure ℤ_[p] K)) ∉ U → y (genericPoint _) ∈ U' →
        ‖(((Scheme.ΓSpecIso (.of K)).hom ((genericPt(p, K, y)).appLE U ⊤ hy φ) : K) :
          PadicAlgCl p)‖ ≤ 1) :
    ∃ ψ : Γ(Z, W), Z.germToFunctionField W ψ = Z.germToFunctionField U φ := by
  haveI := jacobsonSpace_of_finiteType_over_int π
  refine exists_germToFunctionField_eq_of_closedPoints W _ fun x hxW hx => ?_
  by_cases hxU : x ∈ U
  · exact ⟨_, Scheme.algebraMap_germ_eq_germToFunctionField Z hxU φ⟩
  haveI := hn x hxW hxU hx
  obtain ⟨p, hp, hpx⟩ := exists_prime_residueField_eq_zero π hx
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hne
  obtain ⟨K₀, hK₀, H⟩ := exists_padic_point_scheme_one_lt_norm π hx hpx U' hne
  obtain ⟨K, hK, hle, H'⟩ := h p K₀
  obtain ⟨y, hy, h1, h2, h3⟩ := H K hle
  exact absurd (H' y hy (h1 ▸ hxW) (h1 ▸ hxU) h2) (not_le.mpr h3)
end GlobalTheory
