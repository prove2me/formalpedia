-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.gen_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:56:05.668672+00:00
-- url     : https://prove2.me/submissions/17f9da7c-e36a-48a0-a602-a98a1fd8932a

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_6b.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugSurjPf
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
variable {J : Type} [Preorder J] (D : J ⥤ Scheme.{0}) (X : Scheme.{0}) (c : ∀ j, D.obj j ⟶ X)
  (hc : Coc (D ⋙ yoneda) fun j => yoneda.map (c j)) (R : Type) [CommRing R]
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (hcov : ∀ x : X, ∃ j, x ∈ Set.range (c j)) [∀ j, IsOpenImmersion (c j)]
    {T : Scheme.{0}} (g : T ⟶ X) :
    imSv ((chainsP R).map (aug _ hc)) 0
      (ModuleCat.freeMk (ULift.up g) : (((chainsP R).obj (disc.obj (yoneda.obj X))).X 0).obj (op T)) ∈
      Scheme.etaleTopology T := by
  let j : T → J := fun t => (hcov (g t)).choose
  let V : T → T.Opens := fun t => g ⁻¹ᵁ (c (j t)).opensRange
  have hV : ∀ t, t ∈ V t := fun t => (hcov (g t)).choose_spec
  let 𝒰 : T.Cover (Scheme.precoverage @Etale) := Scheme.Cover.mkOfCovers T (fun t => (V t).toScheme)
    (fun t => (V t).ι) (fun t => ⟨t, ⟨t, hV t⟩, by simp⟩)
  refine GrothendieckTopology.superset_covering _ ?_ 𝒰.mem_grothendieckTopology
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨t⟩
  have hr : Set.range ((V t).ι ≫ g) ⊆ Set.range (c (j t)) := by
    rintro _ ⟨y, rfl⟩
    have := (V t).range_ι ▸ Set.mem_range_self (f := (V t).ι) y
    simpa [V] using this
  let a := IsOpenImmersion.lift (c (j t)) ((V t).ι ≫ g) hr
  let σ : Fin (0 + 1) ⥤ J := (Functor.const _).obj (j t)
  refine ⟨ModuleCat.freeMk (ULift.up ((inj (D ⋙ yoneda) (op (SimplexCategory.mk 0)) σ).app (op (V t).toScheme) a)), ?_⟩
  erw [ModuleCat.free_map_apply, ModuleCat.free_map_apply]
  refine congrArg ModuleCat.freeMk (ULift.ext _ _ ?_)
  show (a ≫ D.map (𝟙 (j t))) ≫ c (j t) = (V t).ι ≫ g
  rw [D.map_id, Category.comp_id]
  exact IsOpenImmersion.lift_fac _ _ _
end LateralTheory.CohomologicalPurity.TubeCut
