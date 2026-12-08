-- Prove2me | solution 3 for GroundTheory.Automorphic.HeckeAlgebra.HeckeAlgebraLevel.coe_smul_fixedVectors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:10:21.11499+00:00
-- url     : https://prove2.me/submissions/22bc1b6a-4671-4f72-acb0-e98aa6ee2d3c

import Mathlib
import Definitions.hex_35.hex_7c.Def_GroundTheory_AutomorphicForms_HeckeAlgebra
import Definitions.hex_1b.hex_8d.Def_GroundTheory_AutomorphicForms_HeckeAlgebraLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open Set Filter Topology MeasureTheory
open scoped Pointwise ENNReal
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
open GroundTheory.Automorphic.HeckeAlgebra
variable (μ : Measure G) [μ.IsHaarMeasure] {K : Subgroup G} (hKc : IsCompact (K : Set G))
  (hKo : IsOpen (K : Set G))
variable {μ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
open GroundTheory.Automorphic.HeckeAlgebra.HeckeAlgebraLevel
theorem solution (h : HeckeAlgebraLevel μ K hKc hKo) (v : fixedVectors ρ K) :
    ((h • v : fixedVectors ρ K) : V) = heckeAct μ ρ (h : HeckeAlgebra μ) v := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold HeckeAlgebra; first | rfl | simp_all | ring | omega | grind | aesop)
