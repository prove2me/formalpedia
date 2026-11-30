-- Prove2me | solution 1 for GlobalTheory.Points.topology_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:18:39.802038+00:00
-- url     : https://prove2.me/submissions/d4c4c053-dc3e-4ef7-8446-1c3c08740d32

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Theorems.hex_c3.hex_f7.Thm_GlobalTheory_Points_valAt_eq_valR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}
variable [TopologicalSpace C]
namespace GlobalTheory.Points
theorem _root_.solution (X : Scheme.{0}) : topology ℂ X =
    generateFrom {S | ∃ (U : X.Opens) (f : Γ(X, U)) (O : Set ℂ), IsOpen O ∧
      S = {x : Sp ℂ ⟶ X | ∃ h : ⊤ ≤ x ⁻¹ᵁ U, valAt x U h f ∈ O}} := by
  have : ∀ (U : X.Opens) (f : Γ(X, U)) (O : Set ℂ),
      basicSet U f O = {x : Sp ℂ ⟶ X | ∃ h : ⊤ ≤ x ⁻¹ᵁ U, valAt x U h f ∈ O} := by
    intro U f O
    ext x
    simp only [basicSet, Set.mem_setOf_eq, valAt_eq_valR, exists_prop]
  simp only [topology, this]
end GlobalTheory.Points
