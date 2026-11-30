-- Prove2me | solution 1 for GlobalTheory.HomDescent.surjective_spMap_map_fst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:00:58.242651+00:00
-- url     : https://prove2.me/submissions/6014ffaa-a995-4a09-9109-af76278dc211

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {B : Type} [CommRing B] [Algebra k B] {X : Scheme.{0}} (p : X ⟶ Sp k)
namespace GlobalTheory.HomDescent
theorem _root_.solution {C : Type} [CommRing C] [Algebra k C] :
    Function.Surjective (spMap (Algebra.TensorProduct.map (AlgHom.id k R)
      ((TrivSqZeroExt.fstHom C C C).restrictScalars k)).toRingHom) := by
  have hs : Function.Surjective ((TrivSqZeroExt.fstHom C C C).restrictScalars k) :=
    fun a => ⟨TrivSqZeroExt.inl a, rfl⟩
  intro (x : PrimeSpectrum _)
  have hx : x ∈ Set.range (PrimeSpectrum.comap (Algebra.TensorProduct.map (AlgHom.id k R)
      ((TrivSqZeroExt.fstHom C C C).restrictScalars k)).toRingHom) := by
    rw [range_comap_of_surjective _ _ (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hs),
      PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
    refine (Algebra.TensorProduct.lTensor_ker _ hs).le.trans (Ideal.map_le_iff_le_comap.2 fun a ha => ?_)
    have h0 : a.fst = 0 := ha
    have h2 : a * a = 0 := by ext <;> simp [h0]
    have : (PrimeSpectrum.asIdeal x).IsPrime := PrimeSpectrum.isPrime x
    refine (Ideal.IsPrime.mem_or_mem inferInstance (x := a) (y := a) ?_).elim id id
    rw [h2]; exact zero_mem _
  exact hx
end GlobalTheory.HomDescent
