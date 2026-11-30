-- Prove2me | solution 1 for OAI.DiamondDistortion.Diamond.hasDistortion_iff_all_pairs
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T02:27:27.073102+00:00
-- url     : https://prove2.me/submissions/bb3b1b74-ed60-4e46-a696-75c89b28217e

import Mathlib
import Definitions.hex_81.hex_98.Def_DiamondDistortion
import Definitions.hex_52.hex_d7.Def_OAI_Analysis_DiamondDistortion_SegmentNorm
import Definitions.hex_0b.hex_c9.Def_OAI_Analysis_DiamondDistortion_Ancestry
import Definitions.hex_fd.hex_59.Def_OAI_Analysis_DiamondDistortion_Orthogonality
import Definitions.hex_b9.hex_bd.Def_OAI_Analysis_DiamondDistortion_ForestModels
import Definitions.hex_bc.hex_60.Def_OAI_Analysis_DiamondDistortion_DiamondGraph
import Definitions.hex_c6.hex_91.Def_OAI_Analysis_DiamondDistortion_CoordinateSpace
import Definitions.hex_3f.hex_bc.Def_OAI_Analysis_DiamondDistortion_RecursiveModels
import Definitions.hex_4f.hex_0c.Def_OAI_Analysis_DiamondDistortion_InfimalCost
import Definitions.hex_d2.hex_f6.Def_OAI_Analysis_DiamondDistortion_PathModels
import Definitions.hex_06.hex_b5.Def_OAI_Analysis_DiamondDistortion_StartModels
import Definitions.hex_16.hex_19.Def_OAI_Analysis_DiamondDistortion_CoordinateDual
import Definitions.hex_29.hex_98.Def_OAI_Analysis_DiamondDistortion_Incomparable
import Definitions.hex_3e.hex_78.Def_OAI_Analysis_DiamondDistortion_ModelMaps
import Definitions.hex_3e.hex_ce.Def_OAI_Analysis_DiamondDistortion_EquivalentNorm
import Definitions.hex_b4.hex_d7.Def_OAI_Analysis_DiamondDistortion_UpperFunction
import Definitions.hex_96.hex_03.Def_OAI_Analysis_DiamondDistortion_RecursiveBounds
import Definitions.hex_11.hex_1e.Def_OAI_Analysis_DiamondDistortion_SignCube
import Definitions.hex_c3.hex_63.Def_OAI_Analysis_DiamondDistortion_HeadProjections

open OAI OAI.DiamondDistortion OAI.DiamondDistortion.Diamond
universe u v
open scoped BigOperators Classical Topology
open Set
open scoped ENNReal
variable {X : Type*} [NormedAddCommGroup X]
def h43_edge : (n : ℕ) → Edge n
  | 0 => ()
  | n + 1 => (h43_edge n, 0, false)

theorem solution {k : ℕ} (f : Vertex k → X) (D s : ℝ) :
    HasDistortion k f D s ↔ 0 < s ∧ ∀ u v,
      s*distance k u v ≤ ‖f u-f v‖ ∧ ‖f u-f v‖ ≤ D*s*distance k u v := by
  have hne : endpoint k (h43_edge k) false ≠ endpoint k (h43_edge k) true := by
    cases k with
    | zero => simp [endpoint]
    | succ n => simp [h43_edge, endpoint]
  have hadj : (graph k).Adj (endpoint k (h43_edge k) false) (endpoint k (h43_edge k) true) := by
    rw [graph, SimpleGraph.fromRel_adj]; exact ⟨hne, Or.inl ⟨_, rfl, rfl⟩⟩
  have hd : distance k (endpoint k (h43_edge k) false) (endpoint k (h43_edge k) true) = 1 / 2 ^ k := by
    rw [distance, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]; simp
  constructor
  · rintro ⟨_, hs, h⟩; exact ⟨hs, h⟩
  · rintro ⟨hs, h⟩
    refine ⟨?_, hs, h⟩
    obtain ⟨h1, h2⟩ := h (endpoint k (h43_edge k) false) (endpoint k (h43_edge k) true)
    rw [hd] at h1 h2
    have hp : 0 < s * (1 / 2 ^ k) := by positivity
    by_contra hD
    push_neg at hD
    nlinarith [mul_lt_mul_of_pos_right hD hp]

