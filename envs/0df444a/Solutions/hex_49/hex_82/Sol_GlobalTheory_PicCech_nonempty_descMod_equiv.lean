-- Prove2me | solution 1 for GlobalTheory.PicCech.nonempty_descMod_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T19:46:03.134267+00:00
-- url     : https://prove2.me/submissions/3d47e450-1317-4910-a7a4-a47114c0110b

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_c8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraMapEqOfFaithfullyFlatIncludeLeftEqIStatement
import Definitions.hex_ae.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopMulDescendedSubmoduleOfUnitCocycleEqTopStatement
import Definitions.hex_d7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitDescentCocycleDescendedSubmoduleEqStatement
import Definitions.hex_fc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PicFaithfullyFlatDescentUnitCocycles
import Theorems.hex_ca.hex_39.Thm_GlobalTheory_PicCech_uCoc_map
import Theorems.hex_96.hex_20.Thm_GlobalTheory_PicCech_descMod_map_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.PicCech
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
namespace GlobalTheory.PicCech
theorem _root_.solution [Module.FaithfullyFlat A B] {B' : Type} [CommRing B'] [Algebra A B']
    [Module.FaithfullyFlat A B'] (φ : B →ₐ[A] B') {u : (B ⊗[A] B)ˣ} (hu : UCoc A B u) :
    Nonempty (descMod A B u ≃ₗ[A] descMod A B' (Units.map (Algebra.TensorProduct.map φ φ).toMonoidHom u)) := by
  set u' := Units.map (Algebra.TensorProduct.map φ φ).toMonoidHom u
  have hu' : UCoc A B' u' := uCoc_map φ hu
  haveI : Module.Invertible A (descMod A B u) :=
    inferInstanceAs (Module.Invertible A ((isUnit_descMod hu).unit : Submodule A B))
  haveI : Module.Invertible A (descMod A B' u') :=
    inferInstanceAs (Module.Invertible A ((isUnit_descMod hu').unit : Submodule A B'))
  have hmap := descMod_map_le φ u
  let f : descMod A B u →ₗ[A] descMod A B' u' :=
    (φ.toLinearMap.restrict (p := descMod A B u) (q := descMod A B' u')
      fun b hb => hmap (Submodule.mem_map_of_mem hb))
  have hinv : (descMod A B u⁻¹).map φ.toLinearMap ≤ descMod A B' u'⁻¹ := by
    have := descMod_map_le φ u⁻¹
    rwa [map_inv] at this
  set P := (descMod A B u).map φ.toLinearMap
  have h1 : (1 : Submodule A B') ≤ P * descMod A B' u'⁻¹ := by
    calc (1 : Submodule A B') = (1 : Submodule A B).map φ.toLinearMap := (Submodule.map_one φ).symm
      _ = P * (descMod A B u⁻¹).map φ.toLinearMap := by
          rw [← descMod_mul_inv hu, Submodule.map_mul]
      _ ≤ P * descMod A B' u'⁻¹ := by gcongr
  have hle : descMod A B' u' ≤ P := by
    calc descMod A B' u' = descMod A B' u' * 1 := (mul_one _).symm
      _ ≤ descMod A B' u' * (P * descMod A B' u'⁻¹) := by gcongr
      _ = P * (descMod A B' u' * descMod A B' u'⁻¹) := by ring
      _ = P := by rw [descMod_mul_inv hu', mul_one]
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    obtain ⟨b, hb, rfl⟩ := hle hy
    exact ⟨⟨b, hb⟩, rfl⟩
  exact ⟨LinearEquiv.ofBijective f (Module.Invertible.bijective_of_surjective hsurj)⟩
end GlobalTheory.PicCech
