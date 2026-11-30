-- Prove2me | solution 1 for OAI.CriticalZ3.Coarse.internal_pair_not_exposed
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T21:12:15.453969+00:00
-- url     : https://prove2.me/submissions/cf5d5d90-4232-4c62-a6a9-d4e80edf5591

import Mathlib
import Definitions.hex_0b.hex_00.Def_CriticalZ3
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_CriticalZ3_Basic
import Definitions.hex_59.hex_02.Def_OAI_Probability_CriticalZ3_ProductCylinder
import Definitions.hex_c7.hex_38.Def_OAI_Probability_CriticalZ3_Symmetry
import Definitions.hex_82.hex_3b.Def_OAI_Probability_CriticalZ3_QuarterFaces
import Definitions.hex_29.hex_59.Def_OAI_Probability_CriticalZ3_Resampling
import Definitions.hex_b6.hex_ae.Def_OAI_Probability_CriticalZ3_HyperedgeComparison
import Definitions.hex_1a.hex_ef.Def_OAI_Probability_CriticalZ3_LatticeGraph
import Definitions.hex_55.hex_67.Def_OAI_Probability_CriticalZ3_BoxGeometry
import Definitions.hex_02.hex_29.Def_OAI_Probability_CriticalZ3_LatticePaths
import Definitions.hex_fc.hex_d7.Def_OAI_Probability_CriticalZ3_EntryLayers
import Definitions.hex_98.hex_2d.Def_OAI_Probability_CriticalZ3_SeedTrials
import Definitions.hex_8e.hex_08.Def_OAI_Probability_CriticalZ3_Conditioning
import Definitions.hex_1b.hex_00.Def_OAI_Probability_CriticalZ3_ConditionalQuality
import Definitions.hex_b3.hex_6b.Def_OAI_Probability_CriticalZ3_TrialCounts
import Definitions.hex_c4.hex_76.Def_OAI_Probability_CriticalZ3_ShellProbability
import Definitions.hex_8d.hex_7d.Def_OAI_Probability_CriticalZ3_SeedQuality
import Definitions.hex_d7.hex_6d.Def_OAI_Probability_CriticalZ3_Scales
import Definitions.hex_a1.hex_ae.Def_OAI_Probability_CriticalZ3_Relay
import Definitions.hex_5c.hex_78.Def_OAI_Probability_CriticalZ3_RelayProbability
import Definitions.hex_69.hex_b1.Def_OAI_Probability_CriticalZ3_FiniteTrails
import Definitions.hex_ba.hex_d1.Def_OAI_Probability_CriticalZ3_PlanarBoundary
import Definitions.hex_1e.hex_d7.Def_OAI_Probability_CriticalZ3_Matching
import Definitions.hex_68.hex_6c.Def_OAI_Probability_CriticalZ3_Peierls
import Definitions.hex_8b.hex_11.Def_OAI_Probability_CriticalZ3_Coarse

open OAI OAI.CriticalZ3 OAI.CriticalZ3.Coarse
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators Matrix
open _root_.MeasureTheory ProbabilityTheory Classical
theorem cz_coord_unique (r : ℕ) {a b x : ℤ} (ha : |x - (20*(r:ℤ)+1)*a| ≤ 10*r)
    (hb : |x - (20*(r:ℤ)+1)*b| ≤ 10*r) : a = b := by
  by_contra hne
  have h1 : 1 ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hne)
  have h2 : |(20*(r:ℤ)+1)*(a - b)| ≤ 20*r := by
    have : (20*(r:ℤ)+1)*(a - b) = (x - (20*(r:ℤ)+1)*b) - (x - (20*(r:ℤ)+1)*a) := by ring
    rw [this]
    have := abs_sub (x - (20*(r:ℤ)+1)*b) (x - (20*(r:ℤ)+1)*a)
    linarith
  rw [abs_mul, abs_of_pos (by positivity : (0:ℤ) < 20*r+1)] at h2
  nlinarith

theorem cz_cube_unique (r : ℕ) {v w : Point} {x : Vertex}
    (hv : (Q r v).Contains x) (hw : (Q r w).Contains x) : v = w := by
  rw [Q, Box.contains_cube] at hv hw
  have h0v := hv 0
  have h0w := hw 0
  have h1v := hv 1
  have h1w := hw 1
  simp only [center, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0v h0w h1v h1w
  push_cast at h0v h0w h1v h1w
  have e1 := cz_coord_unique r (by linarith [h0v] : |x 0 - (20*(r:ℤ)+1)*v.1| ≤ 10*r) (by linarith [h0w])
  have e2 := cz_coord_unique r (by linarith [h1v] : |x 1 - (20*(r:ℤ)+1)*v.2| ≤ 10*r) (by linarith [h1w])
  exact Prod.ext e1 e2

theorem solution (m : Model) (r : ℕ) {D : Finset Point}
    (h0 : 0 ∈ D) {v w : Point} (hv : v ∉ D) (hw : w ∉ D) {e : m.Bit}
    (he : m.Internal (PairRegion r v w) e) : e ∉ exposed m r D := by
  intro hex
  have key : ∀ u ∈ D, ∀ y : Vertex, (Q r u).Contains y → y ∈ PairRegion r v w → False := by
    intro u hu y hy hyP
    rcases hyP with h | h
    · exact hv (cz_cube_unique r hy h ▸ hu)
    · exact hw (cz_cube_unique r hy h ▸ hu)
  simp only [exposed, rootBits, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_product] at hex
  cases m
  · obtain ⟨h1, h2⟩ := he
    rcases hex with ((hq | ⟨d, hd⟩) | ⟨u, hu, hq⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, hl⟩
    · simp only [Box.bits, Box.mem_bonds] at hq; exact key 0 h0 _ hq.1 h1
    · simp only [linkBits, mem_interface] at hd
      rcases hd with ⟨hd1, _⟩ | ⟨_, hd2⟩
      · exact key 0 h0 _ hd1 h1
      · exact key 0 h0 _ hd2 h2
    · simp only [Box.bits, Box.mem_bonds] at hq; exact key u hu _ hq.1 h1
    · simp only [linkBits, mem_interface] at hl
      rcases hl with ⟨hl1, _⟩ | ⟨_, hl2⟩
      · exact key a ha _ hl1 h1
      · exact key a ha _ hl2 h2
  · rcases hex with ((hq | ⟨d, hd⟩) | ⟨u, hu, hq⟩) | ⟨⟨a, b⟩, ⟨ha, hb⟩, hl⟩
    · simp only [Box.bits, Box.mem_vertices] at hq; exact key 0 h0 _ hq he
    · simp [linkBits] at hd
    · simp only [Box.bits, Box.mem_vertices] at hq; exact key u hu _ hq he
    · simp [linkBits] at hl

