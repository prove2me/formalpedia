-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise811.not_isCompactElt_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:08.019134+00:00
-- url     : https://prove2.me/submissions/2efc463a-9123-4f41-9097-1a031dbc7734

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Bounds.OrderIso
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Definitions.hex_bf.hex_8b.Def_Scott1980_Neighborhood_Exercise811
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans
import Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
import Theorems.hex_4b.hex_55.Thm_Scott1980_Neighborhood_NeighborhoodSystem_iSupDirected_le
import Theorems.hex_73.hex_78.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iSupDirected
import Theorems.hex_3f.hex_e2.Thm_Scott1980_Neighborhood_Subsystem_trans


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise811
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise811
theorem _root_.solution {β : Type} {F : NeighborhoodSystem β}
    (g : Set.Icc (0 : ℝ) 1 ≃o F.Element) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (htpos : 0 < t) :
    ¬ IsCompactElt (g ⟨t, ht0, ht1⟩) := by
  intro hcompact
  set S : Set (Set.Icc (0 : ℝ) 1) := {x | x.1 ∈ Set.Ico (0 : ℝ) t} with hSdef
  have hmem0 : (⟨0, le_refl 0, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ S := ⟨le_refl 0, htpos⟩
  have : Nonempty S := ⟨⟨_, hmem0⟩⟩
  set fam : S → F.Element := fun x => g x.1 with hfamdef
  have hdir : ∀ i j : S, ∃ k : S, fam i ≤ fam k ∧ fam j ≤ fam k := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨⟨⟨max x.1 y.1, le_max_of_le_left x.2.1, (max_lt hx.2 hy.2).le.trans ht1⟩,
      ⟨le_max_of_le_left x.2.1, max_lt hx.2 hy.2⟩⟩, ?_, ?_⟩
    · exact g.monotone (le_max_left x.1 y.1)
    · exact g.monotone (le_max_right x.1 y.1)
  have hSisLUB : IsLUB S (⟨t, ht0, ht1⟩ : Set.Icc (0 : ℝ) 1) := by
    constructor
    · rintro x hx
      exact hx.2.le
    · intro ub hub
      exact (isLUB_Ico htpos).2 (fun y hy =>
        hub (show (⟨y, hy.1, hy.2.le.trans ht1⟩ : Set.Icc (0 : ℝ) 1) ∈ S from hy))
  have hgSisLUB : IsLUB (g '' S) (g ⟨t, ht0, ht1⟩) := g.isLUB_image'.mpr hSisLUB
  have hrange : Set.range fam = g '' S := by
    ext z
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩
  have hisLUBfam : IsLUB (Set.range fam) (g ⟨t, ht0, ht1⟩) := hrange ▸ hgSisLUB
  have hisLUBiSup : IsLUB (Set.range fam) (iSupDirected fam hdir) :=
    ⟨fun _ ⟨i, hi⟩ => hi ▸ le_iSupDirected fam hdir i,
      fun y hy => iSupDirected_le fam hdir (fun i => hy ⟨i, rfl⟩)⟩
  have heq : iSupDirected fam hdir = g ⟨t, ht0, ht1⟩ := hisLUBiSup.unique hisLUBfam
  obtain ⟨i, hi⟩ := hcompact fam hdir (le_of_eq heq.symm)
  have hle : (⟨t, ht0, ht1⟩ : Set.Icc (0 : ℝ) 1) ≤ i.1 := g.le_iff_le.mp hi
  exact absurd hle (not_le.mpr i.2.2)
end Scott1980.Neighborhood.Exercise811
