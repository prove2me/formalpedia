-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.half_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:49.460587+00:00
-- url     : https://prove2.me/submissions/92a382ed-9819-4b34-8666-743487efcc7d

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution : (2⁻¹ : ℚ) ∉ regAt ξZ pt2 := by
  rintro ⟨s, hs⟩
  let : Algebra ℤ ((Spec (CommRingCat.of ℤ)).presheaf.stalk pt2.1) := StructureSheaf.stalkAlgebra ℤ two
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of ℤ)).presheaf.stalk pt2.1) two.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk ℤ two
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj two.asIdeal.primeCompl s
  have h := congrArg (genMap ξZ pt2) hab
  rw [map_mul, hs, eq_intCast, eq_intCast, map_intCast, map_intCast] at h
  apply b.2
  have : (b.1 : ℚ) = ((2 * a : ℤ) : ℚ) := by push_cast; simp only at h; linarith
  have hb : b.1 = 2 * a := by exact_mod_cast this
  show b.1 ∈ Ideal.span {2}
  rw [hb]; exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
end GlobalTheory.CompanionTheory.Ar.LatModel
