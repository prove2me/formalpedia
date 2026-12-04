-- Prove2me | solution 1 for Formalism.IndefR.Links.hMod_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:32:21.066486+00:00
-- url     : https://prove2.me/submissions/729542f3-2448-48e8-8a55-8f33331dea41

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.PeterssonHilbertSpace
variable {X : Type} [AddCommGroup X] [Module ℂ X]
namespace Formalism.IndefR.Links
theorem _root_.solution {C : Submodule ℂ X} {ip : X → X → ℂ} {M : HMod X} (hM : M.Is C ip) {G : Type} [Group G]
    (a : G → X →ₗ[ℂ] X) (hst : ∀ g, ∀ x ∈ C, a g x ∈ C) (h1 : ∀ x ∈ C, a 1 x = x)
    (hmul : ∀ g h, ∀ x ∈ C, a (g * h) x = a g (a h x)) :
    ∃ ρ : Representation ℂ G M.H, ∀ g x, M.e (ρ g x) = a g (M.e x) := by
  obtain ⟨hinj, hrng, -⟩ := hM
  have hC : ∀ x, M.e x ∈ C := fun x => by
    rw [← hrng]
    exact LinearMap.mem_range_self M.e x
  have hR : ∀ g x, (a g).comp M.e x ∈ LinearMap.range M.e := fun g x => by
    rw [hrng]
    exact hst g _ (hC x)
  let r : G → M.H →ₗ[ℂ] M.H := fun g =>
    (LinearEquiv.ofInjective M.e hinj).symm.toLinearMap.comp (LinearMap.codRestrict _ ((a g).comp M.e) (hR g))
  have key : ∀ z : LinearMap.range M.e, M.e ((LinearEquiv.ofInjective M.e hinj).symm z) = z := fun z =>
    congrArg Subtype.val ((LinearEquiv.ofInjective M.e hinj).apply_symm_apply z)
  have hr : ∀ g x, M.e (r g x) = a g (M.e x) := fun g x => by
    show M.e ((LinearEquiv.ofInjective M.e hinj).symm (LinearMap.codRestrict _ ((a g).comp M.e) (hR g) x)) = _
    exact (key _).trans rfl
  refine ⟨{ toFun := r, map_one' := ?_, map_mul' := ?_ }, hr⟩
  · ext x
    apply hinj
    rw [hr, h1 _ (hC x), Module.End.one_apply]
  · intro g k
    ext x
    apply hinj
    rw [hr, Module.End.mul_apply, hr, hr, hmul g k _ (hC x)]
end Formalism.IndefR.Links
