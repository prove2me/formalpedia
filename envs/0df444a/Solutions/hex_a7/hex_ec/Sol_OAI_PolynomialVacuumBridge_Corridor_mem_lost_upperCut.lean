-- Prove2me | solution 1 for OAI.PolynomialVacuumBridge.Corridor.mem_lost_upperCut
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-10-18T13:29:19.225242+00:00
-- url     : https://prove2.me/submissions/8052f16e-6de1-419d-acb0-2b4d86927565

-- Generated from openai/math@1581d4c lean/OAI/Combinatorics/HoneycombCorridor/ConvexCuts.lean:L87-L101
-- (upload_full_project.md Phase 4): solution for node OAI.PolynomialVacuumBridge.Corridor.mem_lost_upperCut. The node keeps its source
-- declaration (inside its namespace, so name resolution is unchanged) next to the proof-only
-- helpers it needs; the top-level `theorem solution` has its type (`type_of%`) and is proved by it.
import Mathlib
import Definitions.hex_67.hex_8d.Def_HoneycombBridgeFiniteness
import Definitions.hex_1a.hex_ef.Def_OAI_Combinatorics_HoneycombCorridor_Basic
import Definitions.hex_a3.hex_71.Def_OAI_Combinatorics_HoneycombCorridor_Excursions
import Definitions.hex_e4.hex_3b.Def_OAI_Combinatorics_HoneycombCorridor_IntegerPotential
import Definitions.hex_4c.hex_b6.Def_OAI_Combinatorics_HoneycombCorridor_EdgeFlow
import Definitions.hex_db.hex_58.Def_OAI_Combinatorics_HoneycombCorridor_Contours
import Definitions.hex_21.hex_9b.Def_OAI_Combinatorics_HoneycombCorridor_Cells
import Definitions.hex_05.hex_2b.Def_OAI_Combinatorics_HoneycombCorridor_RationalPotential
import Definitions.hex_f7.hex_61.Def_OAI_Combinatorics_HoneycombCorridor_Currents
import Definitions.hex_82.hex_c0.Def_OAI_Combinatorics_HoneycombCorridor_PotentialSupport
import Definitions.hex_6e.hex_d4.Def_OAI_Combinatorics_HoneycombCorridor_Incidence
import Definitions.hex_db.hex_9d.Def_OAI_Combinatorics_HoneycombCorridor_Curvature
import Definitions.hex_31.hex_05.Def_OAI_Combinatorics_HoneycombCorridor_Polygons
import Definitions.hex_c0.hex_29.Def_OAI_Combinatorics_HoneycombCorridor_CollisionPhase
import Definitions.hex_b6.hex_91.Def_OAI_Combinatorics_HoneycombCorridor_CycleSplice
import Definitions.hex_e6.hex_b8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionHistories
import Definitions.hex_c0.hex_cf.Def_OAI_Combinatorics_HoneycombCorridor_PolygonGeometry
import Definitions.hex_e5.hex_9c.Def_OAI_Combinatorics_HoneycombCorridor_CollisionCancellation
import Definitions.hex_fd.hex_e1.Def_OAI_Combinatorics_HoneycombCorridor_Traversals
import Definitions.hex_7e.hex_6f.Def_OAI_Combinatorics_HoneycombCorridor_ReturnCycles
import Definitions.hex_03.hex_c8.Def_OAI_Combinatorics_HoneycombCorridor_CollisionStems
import Definitions.hex_ba.hex_88.Def_OAI_Combinatorics_HoneycombCorridor_CollisionGrouping
import Definitions.hex_f5.hex_e7.Def_OAI_Combinatorics_HoneycombCorridor_Convexity
import Definitions.hex_73.hex_93.Def_OAI_Combinatorics_HoneycombCorridor_FaceBoundary
import Definitions.hex_6c.hex_de.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryCharge
import Definitions.hex_4e.hex_5c.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryContainment
import Definitions.hex_d6.hex_19.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryArcs
import Definitions.hex_74.hex_2d.Def_OAI_Combinatorics_HoneycombCorridor_ConvexDomains
import Definitions.hex_03.hex_6a.Def_OAI_Combinatorics_HoneycombCorridor_VisitRecursion
import Definitions.hex_c1.hex_77.Def_OAI_Combinatorics_HoneycombCorridor_BoundaryFlux
import Definitions.hex_62.hex_7e.Def_OAI_Combinatorics_HoneycombCorridor_ConvexCuts

-- ---- from OAI.Combinatorics.HoneycombCorridor.ConvexCuts ----
namespace OAI

noncomputable section

namespace PolynomialVacuumBridge.Corridor

theorem upperCut_subset (D : Finset Vertex) (k : Fin 3) (A : ℤ) : upperCut D k A ⊆ D :=
  Finset.filter_subset _ _

theorem sourceExits_restrict_iff (D E : Finset Vertex) (hED : E ⊆ D)
    (g : Germ) (w : List Bool) (hw : w ∈ sourceExits D g) :
    w ∈ sourceExits E g ↔ ∀ v ∈ traced g w, v ∈ E := by
  obtain ⟨hs,ht⟩ := (mem_sourceExits D g w).mp hw
  constructor
  · intro he
    exact (stopped_traced E g w ((mem_sourceExits E g w).mp he).1).2
  · intro he
    have hn := (stopped_traced D g w hs).1
    have hout : (terminalGerm g w).1 ∉ E := fun hm => ht (hED hm)
    exact (mem_sourceExits E g w).mpr ⟨stopped_of_trace E g w hn he hout,hout⟩

theorem mem_lost_upperCut (D : Finset Vertex) (g : Germ) (k : Fin 3) (A : ℤ)
    (w : List Bool) : w ∈ sourceExits D g \ sourceExits (upperCut D k A) g ↔
      w ∈ sourceExits D g ∧ ∃ v ∈ traced g w, A ≤ boxIndex v k := by
  classical
  simp only [Finset.mem_sdiff]
  by_cases hw : w ∈ sourceExits D g
  · simp only [hw,true_and,sourceExits_restrict_iff D _ (upperCut_subset D k A) g w hw]
    have hm := (stopped_traced D g w ((mem_sourceExits D g w).mp hw).1).2
    simp only [mem_upperCut,not_forall,not_and,not_lt]
    constructor
    · rintro ⟨v,hv,hnot⟩
      exact ⟨v,hv,hnot (hm v hv)⟩
    · rintro ⟨v,hv,hA⟩
      exact ⟨v,hv,fun _ => hA⟩
  · simp [hw]

end PolynomialVacuumBridge.Corridor

end

end OAI

-- ---- platform node ----
open OAI OAI.PolynomialVacuumBridge OAI.PolynomialVacuumBridge.Corridor


theorem solution : type_of% @_root_.OAI.PolynomialVacuumBridge.Corridor.mem_lost_upperCut := @_root_.OAI.PolynomialVacuumBridge.Corridor.mem_lost_upperCut
