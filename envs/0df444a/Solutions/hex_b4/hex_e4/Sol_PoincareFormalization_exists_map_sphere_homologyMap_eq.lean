-- Prove2me | solution 1 for PoincareFormalization.exists_map_sphere_homologyMap_eq
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-14T04:34:08.271305+00:00
-- url     : https://prove2.me/submissions/827e1687-f6bb-4fc1-9f0a-c4c99549e4c9
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homotopy.HomotopyGroup
import Definitions.hex_f0.hex_6e.Def_SP4Homology
import Definitions.hex_10.hex_aa.Def_SP4HomologyMap
import Definitions.hex_5d.hex_16.Def_PoincareFormalization_HurewiczMap
import Theorems.hex_56.hex_16.Thm_PoincareFormalization_exists_sphereMap_hurewiczMap
import Theorems.hex_fd.hex_30.Thm_PoincareFormalization_hurewiczMap_bijective

set_option autoImplicit false

theorem solution
    (n : ℕ) (hn : 2 ≤ n) (X : Type) [TopologicalSpace X] (x : X)
    (hconn : ∀ k : ℕ, k < n → Subsingleton (HomotopyGroup.Pi k X x))
    (α : SP4Homology.H n ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
    (hα : Submodule.span ℤ {α} = ⊤) (c : SP4Homology.H n X) :
    ∃ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1), X),
      (SP4Homology.map n f).hom α = c := by
  have hn1 : 1 ≤ n := Nat.le_of_succ_le hn
  obtain ⟨ξ, hξ⟩ := (PoincareFormalization.hurewiczMap_bijective n hn X x hconn α hα).2 c
  obtain ⟨f, -, hf⟩ := (PoincareFormalization.exists_sphereMap_hurewiczMap n hn1 X x α).1 ξ
  exact ⟨f, hf.trans hξ⟩
