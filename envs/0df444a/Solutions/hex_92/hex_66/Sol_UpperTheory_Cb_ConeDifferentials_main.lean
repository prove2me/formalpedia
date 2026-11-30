-- Prove2me | solution 1 for UpperTheory.Cb.ConeDifferentials.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:15:38.801586+00:00
-- url     : https://prove2.me/submissions/bb31b302-3a69-48c8-94f5-2c45a2dedc06

import Mathlib
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Definitions.hex_3a.hex_5c.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_HocolimAugmentationInjectiveOfPurityInputs
import Theorems.hex_55.hex_89.Thm_UpperTheory_Cb_ConeDifferentials_bdy_abs
import Theorems.hex_42.hex_5e.Thm_UpperTheory_Cb_ConeDifferentials_exists_below
import Theorems.hex_d6.hex_d6.Thm_UpperTheory_Cb_ConeDifferentials_exists_open
import Theorems.hex_4b.hex_96.Thm_UpperTheory_Cb_ConeDifferentials_coc_eq
import Theorems.hex_12.hex_ec.Thm_UpperTheory_Cb_ConeDifferentials_aug_val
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.CohomologicalPurity.TubeCut
open UpperTheory UpperTheory.Cb UpperTheory.Cb.ConeDifferentials
variable {R : Type} [CommRing R]
namespace UpperTheory.Cb.ConeDifferentials
theorem _root_.solution : EtaleAugInjAt := by
  classical
  intro J _ D X c hopen hcov hdir hc R _ n T x hx hb t
  let Z := D ⋙ yoneda
  let xs : ULift (Sx (hoc Z) n T) →₀ ULift.{1} R := x
  let v : ULift (Sx (hoc Z) n T) → (Z.flip.obj T).Elements := fun u => (ch Z u.down).obj 0
  let g : ULift (Sx (hoc Z) n T) → (T.unop ⟶ X) := fun u => pa Z (aug _ hc) T n u.down
  have hg : ∀ u, g u = (show T.unop ⟶ D.obj (v u).1 from (v u).2) ≫ c (v u).1 :=
    fun u => aug_val D c hc u.down
  let S : (T.unop ⟶ X) → Finset J := fun g' =>
    ((xs.support).filter (fun u => g u = g')).image (fun u => (v u).1)
  have hS : ∀ g', ∀ j ∈ S g', g' t ∈ Set.range (c j) := by
    intro g' j hj
    simp only [S, Finset.mem_image, Finset.mem_filter] at hj
    obtain ⟨u, ⟨-, rfl⟩, rfl⟩ := hj
    rw [hg u]
    exact ⟨_, (Scheme.Hom.comp_apply _ _ _).symm⟩
  choose l hl1 hl2 using fun g' =>
    exists_below (fun j => Set.range (c j)) hcov hdir (g' t) (S g') (hS g')
  obtain ⟨V, htV, hVO⟩ := exists_open t (xs.support.image g) (fun g' => g' ⁻¹ᵁ (c (l g')).opensRange)
    (fun g' _ => hl1 g')
  refine ⟨V, htV, ?_⟩
  rcases xs.support.eq_empty_or_nonempty with hF | ⟨u0, -⟩
  · have hx0 : x = 0 := Finsupp.support_eq_empty.mp hF
    rw [hx0, map_zero]
    exact ⟨0, map_zero _⟩
  let e : (T.unop ⟶ X) → (Z.flip.obj (op V)).Elements := fun g' =>
    if h : Set.range (V.ι ≫ g').base ⊆ Set.range (c (l g')).base then
      ⟨l g', IsOpenImmersion.lift (c (l g')) (V.ι ≫ g') h⟩
    else ⟨(v u0).1, V.ι ≫ (show T.unop ⟶ D.obj (v u0).1 from (v u0).2)⟩
  refine bdy_abs Z V.ι.op (aug _ hc) e x hx hb ?_
  intro u hu
  have hsu : u ∈ xs.support := Finsupp.mem_support_iff.mpr hu
  have hmem : g u ∈ xs.support.image g := Finset.mem_image_of_mem g hsu
  have hrange : Set.range (V.ι ≫ g u).base ⊆ Set.range (c (l (g u))).base := by
    rintro _ ⟨w, rfl⟩
    have hw : V.ι w ∈ V := by
      exact (Scheme.Opens.range_ι V).le ⟨w, rfl⟩
    exact hVO _ hmem hw
  have hle : l (g u) ≤ (v u).1 :=
    hl2 _ _ (Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hsu, rfl⟩, rfl⟩)
  have he : e (g u) = ⟨l (g u), IsOpenImmersion.lift (c (l (g u))) (V.ι ≫ g u) hrange⟩ :=
    dif_pos hrange
  show Nonempty (e (g u) ⟶ _)
  rw [he]
  refine ⟨⟨homOfLE hle, ?_⟩⟩
  change IsOpenImmersion.lift (c (l (g u))) (V.ι ≫ g u) hrange ≫ D.map (homOfLE hle) =
    V.ι ≫ (show T.unop ⟶ D.obj (v u).1 from (v u).2)
  rw [← cancel_mono (c (v u).1), Category.assoc, coc_eq D c hc, IsOpenImmersion.lift_fac,
    Category.assoc, ← hg u]
end UpperTheory.Cb.ConeDifferentials
