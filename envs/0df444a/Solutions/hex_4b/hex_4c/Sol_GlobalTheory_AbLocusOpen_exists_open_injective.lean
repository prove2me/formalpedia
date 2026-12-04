-- Prove2me | solution 1 for GlobalTheory.AbLocusOpen.exists_open_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:31.831861+00:00
-- url     : https://prove2.me/submissions/e150954b-8ec6-4c58-98de-c777de0f847e

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionMulCardToricTorsion
import Definitions.hex_9b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnramifiedExtTorsionPointsGoodReduction
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Theorems.hex_47.hex_cb.Thm_GlobalTheory_AbLocusOpen_exists_sections
import Theorems.hex_71.hex_47.Thm_GlobalTheory_AbLocusOpen_comp_eq_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLocusOpen
namespace GlobalTheory.AbLocusOpen
theorem _root_.solution {S : Scheme.{0}} (X : Over S) [Etale X.hom] [IsSeparated X.hom]
    {K : Type} [Field K] (t : Sp K ⟶ S) (p : Sp K) (n : ℕ) (x : Fin n → (Over.mk t ⟶ X))
    (hx : Function.Injective x) :
    ∃ U : Set S, IsOpen U ∧ t p ∈ U ∧ ∀ s ∈ U, ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (t' : Sp K' ⟶ S),
      s ∈ Set.range t' ∧ ∃ x' : Fin n → (Over.mk t' ⟶ X), Function.Injective x' := by
  obtain ⟨Z, hZ, z, σ, h⟩ := exists_sections X (Over.mk t) n x
  let V : Set Z.left := ⋂ (i : Fin n) (j : Fin n) (_ : i ≠ j), (Set.range (equalizer.ι (σ i) (σ j)).left)ᶜ
  have hV : IsOpen V := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => by
      have := isClosedImmersion_equalizer_ι_left (σ i) (σ j)
      exact (equalizer.ι (σ i) (σ j)).left.isClosedEmbedding.isClosed_range.isOpen_compl
  refine ⟨Z.hom '' V, Z.hom.isOpenMap V hV, ⟨z.left p, ?_, ?_⟩, ?_⟩
  · refine Set.mem_iInter.2 fun i => Set.mem_iInter.2 fun j => Set.mem_iInter.2 fun hij hm => hij (hx ?_)
    rw [← h, ← h]
    exact (comp_eq_iff _ _ z p).2 hm
  · rw [← Scheme.Hom.comp_apply, Over.w]; rfl
  · rintro _ ⟨v, hv, rfl⟩
    let K' := AlgebraicClosure (Z.left.residueField v)
    let u : Sp K' ⟶ Z.left := spMap (algebraMap (Z.left.residueField v) K') ≫ Z.left.fromSpecResidueField v
    have q : Sp K' := (default : PrimeSpectrum K')
    have hu : u q = v := Scheme.fromSpecResidueField_apply v _
    let u' : Over.mk (u ≫ Z.hom) ⟶ Z := Over.homMk u rfl
    refine ⟨K', inferInstance, inferInstance, u ≫ Z.hom, ⟨q, congrArg (fun y => Z.hom y) hu⟩,
      fun i => u' ≫ σ i, fun i j hij => by_contra fun hne => ?_⟩
    have hm := (comp_eq_iff _ _ u' q).1 hij
    exact Set.mem_iInter.1 (Set.mem_iInter.1 (Set.mem_iInter.1 hv i) j) hne (hu ▸ hm)
end GlobalTheory.AbLocusOpen
