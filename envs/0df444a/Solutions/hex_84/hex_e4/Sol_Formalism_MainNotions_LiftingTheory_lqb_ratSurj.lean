-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lqb_ratSurj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:29:54.954566+00:00
-- url     : https://prove2.me/submissions/55835228-9a13-4e83-801b-3d36a3232464

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_f3.hex_4a.Thm_Formalism_MainNotions_LiftingTheory_cocycle_lifts_to_cover
import Theorems.hex_84.hex_2f.Thm_Formalism_MainNotions_LiftingTheory_hom_differential_comm
import Theorems.hex_ce.hex_65.Thm_Formalism_MainNotions_LiftingTheory_differential_linear_combination

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A] {B : Formalism.CoboundaryTransfers.Base O A} {M : ℕ}
  {D₀ D₁ : Type} [AddCommGroup D₀] [Module A D₀] [Module O D₀] [IsScalarTower O A D₀]
  [AddCommGroup D₁] [Module A D₁] [Module O D₁] [IsScalarTower O A D₁]
  {W₀ : Formalism.CoboundaryTransfers.WachMod B M D₀} {W₁ : Formalism.CoboundaryTransfers.WachMod B M D₁}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (ι : Formalism.CoboundaryTransfers.Hom W₀ W₁) (hX : Function.Surjective (fun x : D₀ => B.X • x))
    (hinj : Function.Injective ι.f) (hsat : ∀ x₀, ι.f x₀ ∈ W₁.N → x₀ ∈ W₀.N)
    (hrat : ∀ y₁ z₁, W₁.C1 y₁ z₁ → (∃ d, ι.f d = W₁.d1 y₁ z₁) →
      ∃ k : ℕ, ∃ y₀ z₀, W₀.C1 y₀ z₀ ∧ ι.f (W₀.d1 y₀ z₀) = ((B.p : O) ^ k) • W₁.d1 y₁ z₁) :
    Formalism.CoboundaryTransfers.RatSurj (lqbS ι hX hinj hsat) := by
  intro y z hyz
  obtain ⟨y₁, z₁, hC, rfl, rfl⟩ := cocycle_lifts_to_cover ι hX y z hyz.1
  have hd : (Submodule.Quotient.mk (W₁.d1 y₁ z₁) : lqbD ι) = 0 := hyz.2
  obtain ⟨k, y₀, z₀, hC₀, hk⟩ := hrat y₁ z₁ hC ((lqb_mk_eq_zero ι _).1 hd)
  obtain ⟨hy₁, m₁, hm₁, hz₁⟩ := hC
  obtain ⟨hy₀, m₀, hm₀, hz₀⟩ := hC₀
  refine ⟨k, ((B.p : O) ^ k) • y₁ - ι.f y₀, ((B.p : O) ^ k) • z₁ - ι.f z₀, ⟨⟨?_, ?_⟩, ?_⟩, 0,
    Submodule.zero_mem _, ?_, ?_⟩
  · change B.Q ^ M • (((B.p : O) ^ k) • y₁ - ι.f y₀) ∈ W₁.N
    rw [smul_sub, smul_comm, ← map_smul]
    exact W₁.N.sub_mem (W₁.N.smul_of_tower_mem _ hy₁) (ι.N_le _ hy₀)
  · refine ⟨((B.p : O) ^ k) • m₁ - ι.f m₀,
      W₁.N.sub_mem (W₁.N.smul_of_tower_mem _ hm₁) (ι.N_le _ hm₀), ?_⟩
    rw [smul_sub, ← map_smul, ← hz₀, smul_comm, ← hz₁]
  · rw [differential_linear_combination, ← hom_differential_comm, hk, sub_self]
  · change (Submodule.Quotient.mk (((B.p : O) ^ k) • y₁ - ι.f y₀) : lqbD ι) = _
    rw [Submodule.Quotient.mk_sub, (lqb_mk_eq_zero ι _).2 ⟨y₀, rfl⟩, sub_zero, map_zero, sub_zero,
      add_zero]
    rfl
  · change (Submodule.Quotient.mk (((B.p : O) ^ k) • z₁ - ι.f z₀) : lqbD ι) = _
    rw [Submodule.Quotient.mk_sub, (lqb_mk_eq_zero ι _).2 ⟨z₀, rfl⟩, sub_zero, map_zero, sub_zero,
      add_zero]
    rfl
end Formalism.MainNotions.LiftingTheory
