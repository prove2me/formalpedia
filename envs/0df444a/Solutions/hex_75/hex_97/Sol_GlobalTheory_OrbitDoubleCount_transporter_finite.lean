-- Prove2me | solution 1 for GlobalTheory.OrbitDoubleCount.transporter_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:44:23.060485+00:00
-- url     : https://prove2.me/submissions/00044991-623b-4e7b-b841-b5dc6044fc13

import Mathlib
import Definitions.hex_a3.hex_05.Def_Formalism_LocalToGlobal_IndefiniteReal_Bridge
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_7a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightedFibreSumsEq
import Theorems.hex_cf.hex_f0.Thm_GlobalTheory_OrbitDoubleCount_transporter_isEmpty
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Bridge Formalism.L2.DIV Formalism.DivisionValues Formalism.L2.Col NumberField MeasureTheory Polynomial
open GlobalTheory
open GlobalTheory.OrbitDoubleCount
namespace GlobalTheory.OrbitDoubleCount
theorem _root_.solution {Γ Y : Type} [Group Γ] [MulAction Γ Y] (u v : Y)
    [Finite (MulAction.stabilizer Γ v)] : Finite {γ : Γ // γ • u = v} := by
  by_cases h : u ∈ MulAction.orbit Γ v
  · obtain ⟨δ, rfl⟩ := h
    exact Finite.of_equiv _ (transporterEquiv v δ).symm
  · haveI := transporter_isEmpty u v h
    infer_instance
end GlobalTheory.OrbitDoubleCount
