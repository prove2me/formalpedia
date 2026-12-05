-- Prove2me | solution 1 for WeilConjectures.Etale.CohColim.cechAcyclic_colimit
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:21:39.381242+00:00
-- url     : https://prove2.me/submissions/2d7fdca5-05e8-480e-a996-cc1d787666b2

import Mathlib
import Definitions.hex_88.hex_22.Def_WeilConjectures_Etale_CohColimCech

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.CohColim.cechAcyclic_colimit`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u uK vK

open Cech

section Cech

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
  {J : GrothendieckTopology C}
  {K : Type uK} [Category.{vK} K] [IsFiltered K]
  [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
  {D : K ⥤ Sheaf J AddCommGrpCat.{u + 1}} {c : Cocone D}

/-- A filtered colimit of Čech-acyclic sheaves is Čech-acyclic when sections on the nerve commute with the colimit -/
theorem _root_.solution {U : C} (𝒰 : Family.{u + 1} U) [Finite 𝒰.ι]
    (hsec : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι), SecColim c (nerve 𝒰 σ))
    (hD : ∀ k, CechAcyclic 𝒰 (D.obj k).obj) : CechAcyclic 𝒰 c.pt.obj := by
  intro n γ hγ
  let ι : ∀ k, (D.obj k).obj ⟶ c.pt.obj := fun k ↦ (c.ι.app k).hom

  have hrep : ∀ σ : Fin (n + 1 + 1) → 𝒰.ι, ∃ (k : K) (t : ToType ((D.obj k).obj.obj
      (op (nerve 𝒰 σ)))), (c.ι.app k).hom.app _ t = γ σ := fun σ ↦ sec_exists_rep (hsec σ) _
  choose k t ht using hrep
  obtain ⟨m, ⟨g⟩⟩ := exists_common_upper' k
  let γm : Cochain 𝒰 (D.obj m).obj (n + 1) := fun σ ↦ (D.map (g σ)).hom.app _ (t σ)
  have hγm : mapCochain 𝒰 (ι m) (n + 1) γm = γ := funext fun σ ↦
    (ι_w_apply (g σ) _ (t σ)).trans (ht σ)

  have hd0 : ∀ τ, (c.ι.app m).hom.app _ (dC 𝒰 (D.obj m).obj (n + 1) γm τ) = 0 := fun τ ↦ by
    have h1 : dC 𝒰 c.pt.obj (n + 1) (mapCochain 𝒰 (ι m) (n + 1) γm) =
        mapCochain 𝒰 (ι m) (n + 1 + 1) (dC 𝒰 (D.obj m).obj (n + 1) γm) :=
      dC_mapCochain 𝒰 (ι m) (n + 1) γm
    rw [hγm, hγ] at h1
    exact (congr_fun h1 τ).symm
  have hdie : ∀ τ : Fin (n + 1 + 1 + 1) → 𝒰.ι, ∃ (m' : K) (f : m ⟶ m'),
      (D.map f).hom.app _ (dC 𝒰 (D.obj m).obj (n + 1) γm τ) = 0 := fun τ ↦
    sec_exists_map_eq_zero (hsec τ) _ (hd0 τ)
  choose m' f hf using hdie
  obtain ⟨M, h, g', hg'⟩ := exists_common_coeq' m m' f
  let γM : Cochain 𝒰 (D.obj M).obj (n + 1) := mapCochain 𝒰 (D.map h).hom (n + 1) γm
  have hdM : dC 𝒰 (D.obj M).obj (n + 1) γM = 0 := by
    rw [dC_mapCochain]
    funext τ
    rw [mapCochain_apply, ← hg' τ, map_comp_apply', hf τ, map_zero]
    rfl
  obtain ⟨b, hb⟩ := hD M n γM hdM
  refine ⟨mapCochain 𝒰 (ι M) n b, ?_⟩
  have h2 : dC 𝒰 c.pt.obj n (mapCochain 𝒰 (ι M) n b) =
      mapCochain 𝒰 (ι M) (n + 1) (dC 𝒰 (D.obj M).obj n b) := dC_mapCochain 𝒰 (ι M) n b
  rw [h2, hb, ← hγm]
  funext σ
  exact ι_w_apply h _ (γm σ)

end Cech

end WeilConjectures.Etale.CohColim
end

end
