-- Prove2me | solution 1 for GroundTheory.LocalField.unitsModCoset_subset
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:17:39.084391+00:00
-- url     : https://prove2.me/submissions/06d82f45-5a81-4696-9008-bcb54bf5a906

import Definitions.hex_b5.hex_6e.Def_GroundTheory_LocalFields_LocalZetaEpsilon
import Definitions.hex_47.hex_0e.Def_GroundTheory_LocalFields_LocalZetaGauss
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel MeasureTheory Measure Topology Filter
open scoped WithZero NNReal ENNReal Pointwise
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem _root_.solution {c : ℕ} (t : unitsModFiltration K c) :
    unitsModCoset t ⊆ (unitFiltrationUnits K 0 : Set Kˣ)  := by
  intro x hx
  have h1 : unitsModRep t ∈ unitFiltrationUnits K 0 := (Quotient.out t : unitFiltrationUnits K 0).2
  have h2 : (unitsModRep t)⁻¹ * x ∈ unitFiltrationUnits K c := hx
  have h3 : unitFiltrationUnits K c ≤ unitFiltrationUnits K 0 :=
    Subgroup.map_mono (unitFiltration_antitone K (Nat.zero_le c))
  have h4 := mul_mem h1 (h3 h2)
  simpa using h4

