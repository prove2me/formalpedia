-- Prove2me | solution 1 for GroundTheory.Global.map_notMem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:28:26.795322+00:00
-- url     : https://prove2.me/submissions/0c3837b3-f4f8-4734-9228-d86498f4b96c

import Mathlib
import Definitions.hex_63.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionPoints
import Definitions.hex_b6.hex_19.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionGauss
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion
import Definitions.hex_14.hex_e3.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing GroundTheory.Arith.Abelian WeierstrassCurve.Affine
variable {𝒪₁ 𝒪₂ : Type*} [CommRing 𝒪₁] [IsDomain 𝒪₁] [IsDiscreteValuationRing 𝒪₁]
  [CommRing 𝒪₂] [IsDomain 𝒪₂] [IsDiscreteValuationRing 𝒪₂]
  (K₁ K₂ : Type*) [Field K₁] [Field K₂] [Algebra 𝒪₁ K₁] [IsFractionRing 𝒪₁ K₁] [Algebra 𝒪₂ K₂]
  [IsFractionRing 𝒪₂ K₂] {f : 𝒪₁ →+* 𝒪₂} [IsLocalHom f] {σ : K₁ →+* K₂}
  (hσ : σ.comp (algebraMap 𝒪₁ K₁) = (algebraMap 𝒪₂ K₂).comp f) (W : WeierstrassCurve 𝒪₁)
include hσ
namespace GroundTheory.Global
theorem _root_.solution {X : K₁} (hX : X ∉ Set.range (algebraMap 𝒪₁ K₁)) :
    σ X ∉ Set.range (algebraMap 𝒪₂ K₂) := by
  rintro ⟨s, hs⟩
  obtain ⟨t, htm, ht⟩ := exists_inv_mem_of_notMem_range K₁ hX
  have hX0 : X ≠ 0 := fun h => hX ⟨0, by rw [h, map_zero]⟩
  have h1 : algebraMap 𝒪₂ K₂ (s * f t) = 1 := by
    rw [map_mul, hs, ← RingHom.comp_apply, ← hσ, RingHom.comp_apply, ht, ← map_mul,
      mul_inv_cancel₀ hX0, map_one]
  have hu : IsUnit (f t) := isUnit_iff_exists_inv.mpr ⟨s,
    IsFractionRing.injective 𝒪₂ K₂ (by rw [mul_comm, h1, map_one])⟩
  exact (mem_maximalIdeal _).1 htm (isUnit_of_map_unit f t hu)
end GroundTheory.Global
