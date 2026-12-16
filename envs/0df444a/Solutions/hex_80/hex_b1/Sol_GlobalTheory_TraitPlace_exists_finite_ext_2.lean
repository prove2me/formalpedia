-- Prove2me | solution 2 for GlobalTheory.TraitPlace.exists_finite_ext
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:43:27.710811+00:00
-- url     : https://prove2.me/submissions/bb185180-a7b5-401e-9690-00e8b82881cb

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_a2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCompleteDvrIntegralClosureFinite
import Definitions.hex_46.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelGoodAtAllPrimesAndIdx
import Definitions.hex_bd.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionEmbedding
import Definitions.hex_90.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrLocalFiniteExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.TraitPlace
theorem _root_.solution (F K : Type) [Field F] [CharZero F] [FiniteDimensional ℚ F] [Field K] [CharZero K] :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L), FiniteDimensional K L ∧ Nonempty (F →+* L) := by
  let Kb := AlgebraicClosure K
  let φ : F →ₐ[ℚ] Kb := IsAlgClosed.lift
  let b := Module.finBasis ℚ F
  let S : Set Kb := Set.range (fun i => φ (b i))
  have hSf : S.Finite := Set.finite_range _
  haveI : Finite S := hSf.to_subtype
  let L := IntermediateField.adjoin K S
  have hint : ∀ x ∈ S, IsIntegral K x := fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin hint
  have hmem : ∀ x : F, φ x ∈ L := by
    intro x
    rw [← b.sum_repr x, map_sum]
    refine L.sum_mem fun i _ => ?_
    rw [Rat.smul_def, map_mul, map_ratCast]
    refine L.mul_mem ?_ (IntermediateField.subset_adjoin K S ⟨i, rfl⟩)
    have : ((b.repr x i : ℚ) : Kb) = algebraMap K Kb ((b.repr x i : ℚ) : K) := by simp
    rw [this]
    exact L.algebraMap_mem _
  exact ⟨L, inferInstance, inferInstance, inferInstance, ⟨(φ : F →+* Kb).codRestrict L.toSubfield hmem⟩⟩
