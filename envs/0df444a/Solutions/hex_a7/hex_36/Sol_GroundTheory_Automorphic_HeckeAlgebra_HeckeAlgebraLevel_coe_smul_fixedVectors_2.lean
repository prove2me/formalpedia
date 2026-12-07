-- Prove2me | solution 2 for GroundTheory.Automorphic.HeckeAlgebra.HeckeAlgebraLevel.coe_smul_fixedVectors
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:22:45.274291+00:00
-- url     : https://prove2.me/submissions/5eeb3251-0ff6-4a6f-bf46-8b2135654ec7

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
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
