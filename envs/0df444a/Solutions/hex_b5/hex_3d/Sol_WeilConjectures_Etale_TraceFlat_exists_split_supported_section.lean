-- Prove2me | solution 1 for WeilConjectures.Etale.TraceFlat.exists_split_supported_section
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:52:58.954119+00:00
-- url     : https://prove2.me/submissions/403b3700-11b4-4b56-8e7c-bc78a1c04a76

import Mathlib
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Theorems.hex_41.hex_75.Thm_WeilConjectures_Etale_TraceFlat_exists_neighbourhood_in_open
import Theorems.hex_0d.hex_58.Thm_WeilConjectures_Etale_TraceFlat_exists_supported_component_sections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.TraceFlat.exists_split_supported_section`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.TraceFormula.Finiteness (germ)

namespace WeilConjectures.Etale.TraceFlat

variable {U P Y : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j]
  (p : P ⟶ Y) [IsFinite p] {K : Type} [Field K] [IsAlgClosed K]
  (s : Spec (.of K) ⟶ Y) (F : SmallEtaleAbelianSheaf Y)

local notation "G" => Functor.obj (smallEtalePullback p) F
local notation "H" => Functor.obj (smallEtalePushforward p) G
local notation "Hs" => Functor.obj (smallEtalePushforward p)
  (Functor.obj (smallEtalePullback (j ≫ p) ⋙ shriek j) F)
local notation "Q" => smallEtaleBaseChange p

set_option backward.isDefEq.respectTransparency.types false in

/-- A supported section splits near a geometric point with pieces inside the open -/
theorem _root_.solution (V : Y.Etale)
    (x : (Scheme.pointSmallEtale s).fiber.obj V) (a : ToType ((Hs).obj.obj (op V))) :
    let α := (smallEtalePushforward p).map ((forgetSupport j p).app F)
    ∃ (W : Y.Etale) (w : (Scheme.pointSmallEtale s).fiber.obj W) (g : W ⟶ V)
      (D : FibPt p s → P.Etale) (i : ∀ t, D t ⟶ (Q).obj W)
      (b : FibPt p s → ToType (F.obj.obj (op W))),
      (Scheme.pointSmallEtale s).fiber.map g w = x ∧
      (∀ t, IsOpenImmersion (i t).left) ∧
      (⋃ t, Set.range (i t).left = Set.univ) ∧
      (∀ t u, t ≠ u → Disjoint (Set.range (i t).left) (Set.range (i u).left)) ∧
      (∀ t, b t = 0 ∨ Set.range (D t).hom ⊆ Set.range j) ∧
      (∀ t, (G).obj.map (i t).op ((H).obj.map g.op (α.hom.app (op V) a)) =
        (G).obj.map (i t).op
          (((smallEtalePullbackPushforwardAdjunction p).unit.app F).hom.app (op W) (b t))) := by
  classical
  let pt := Scheme.pointSmallEtale s
  let η := (smallEtalePullbackPushforwardAdjunction p).unit.app F
  let α := (smallEtalePushforward p).map ((forgetSupport j p).app F)
  let a₀ := α.hom.app (op V) a
  obtain ⟨W, w, g, b, hg, hb, hz⟩ := exists_supported_component_sections j p s F V x a
  let aW := (H).obj.map g.op a₀
  have hb' (t : FibPt p s) : germ F w (b t) = traceComponent p s F t (germ H w aW) := by
    exact (hb t).trans (congrArg (fun z ↦ traceComponent p s F t z)
      ((pt.toPresheafFiber_w_apply g w (H).obj a₀).trans
        (congrArg (fun y ↦ germ H y a₀) hg)).symm)
  have hlocal (t : FibPt p s) :
      ∃ (N : P.Etale) (k : N ⟶ (Q).obj W)
        (n : (Scheme.pointSmallEtale t.val).fiber.obj N),
        (Scheme.pointSmallEtale t.val).fiber.map k n = liftPt p s t w ∧
        ((G).obj.map k.op aW = (G).obj.map k.op (η.hom.app (op W) (b t))) ∧
        (b t = 0 ∨ Set.range N.hom ⊆ Set.range j) := by
    obtain ⟨N, k, n, hn, he⟩ := exists_component_unit_refinement p s F W w t aW (b t) (hb' t)
    by_cases ht : t.val default ∈ Set.range j
    · obtain ⟨N', l, n', hn', hsub⟩ := exists_neighbourhood_in_open j t.val ht N n
      refine ⟨N', l ≫ k, n', ?_, ?_, Or.inr hsub⟩
      · rw [Functor.map_comp, comp_apply, hn', hn]
      · simpa only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
          congrArg (fun v ↦ (G).obj.map l.op v) he
    · exact ⟨N, k, n, hn, he, Or.inl (hz t ht)⟩
  choose N k n hn he hsub using hlocal
  have hn' (t : FibPt p s) : (n t).left ≫ (k t).left = fibLift p s w.left (Over.w w) t :=
    congrArg (fun y ↦ y.left) (hn t)
  obtain ⟨_, W', g', l', hl', D, i, m, _, hlg, hi, hopen, hcov, hdisj, _, _⟩ :=
    exists_point_cover p s W w.left (Over.w w) N k (fun t ↦ (n t).left) hn'
  let w' : pt.fiber.obj W' := Over.homMk l' hl'
  have hg' : pt.fiber.map g' w' = w := Over.OverMorphism.ext hlg
  refine ⟨W', w', g' ≫ g, D, i, fun t ↦ F.obj.map g'.op (b t),
    ?_, hopen, hcov, hdisj, ?_, ?_⟩
  · rw [Functor.map_comp, comp_apply, hg', hg]
  · intro t
    rcases hsub t with hz | hsub
    · left
      change (F.obj.map g'.op) (b t) = 0
      rw [hz, map_zero]
    · right
      rintro _ ⟨z, rfl⟩
      exact hsub ⟨(m t).left z,
        (congrArg (fun v : (D t).left ⟶ P ↦ v z) (MorphismProperty.Over.w (m t)))⟩
  · intro t
    have res (z : ToType ((G).obj.obj (op ((Q).obj W)))) :
        (G).obj.map (i t).op ((G).obj.map ((Q).map g').op z) =
          (G).obj.map (m t).op ((G).obj.map (k t).op z) := by
      simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
      exact congrArg (fun h : D t ⟶ (Q).obj W ↦ (G).obj.map h.op z) (hi t)
    have ha' : (H).obj.map (g' ≫ g).op a₀ = (G).obj.map ((Q).map g').op aW := by
      rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      rfl
    have hη : (G).obj.map ((Q).map g').op (η.hom.app (op W) (b t)) =
        η.hom.app (op W') (F.obj.map g'.op (b t)) :=
      (ConcreteCategory.congr_hom (η.hom.naturality g'.op) (b t)).symm
    rw [ha', ← hη, res, res, he t]

end WeilConjectures.Etale.TraceFlat
end

end
