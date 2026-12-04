-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.chart_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:55:18.21265+00:00
-- url     : https://prove2.me/submissions/61523c25-9ee5-462d-b796-75f3cad521ba

import Mathlib
import Definitions.hex_7a.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotMeas
import Definitions.hex_04.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_QuotIndepPf
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {C : Type*} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (S : Set H) (κ : H → C) (φ : C → H) (hκ : Continuous κ) (hφ : Continuous φ)
    (hφS : ∀ c, φ c ∈ S) (hφκ : ∀ y ∈ S, φ (κ y) = y) : IsClosed S := by
  have hS : S = {y | φ (κ y) = y} := by
    ext y
    constructor
    · exact hφκ y
    · intro h
      have h' : φ (κ y) = y := h
      exact h' ▸ hφS (κ y)
  rw [hS]
  exact isClosed_eq (hφ.comp hκ) continuous_id
end Formalism.L2.SG.Pf.Carrier.JointQuot
