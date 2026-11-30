-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Moves.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:35:23.355951+00:00
-- url     : https://prove2.me/submissions/dcd701f9-5890-45a7-a926-6d3f694153e9

import Mathlib
import Definitions.hex_14.hex_51.Def_GroundTheory_PAdicHodge_FieldOfNormsTower
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Theorems.hex_81.hex_bc.Thm_GroundTheory_PAdicHodge_nrm_add_le_of_le
import Theorems.hex_95.hex_3f.Thm_GroundTheory_PAdicHodge_nrm_algEquiv
import Theorems.hex_16.hex_84.Thm_GroundTheory_PAdicHodge_nrm_mul
import Theorems.hex_89.hex_44.Thm_GroundTheory_PAdicHodge_nrm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable (F : IntermediateField K Ω) [FiniteDimensional K F]
variable {F} (σ : Gal(Ω/K)) (r : ℝ)
variable {σ r}
namespace GroundTheory.PAdicHodge
namespace Moves
theorem _root_.solution (_hr : 0 ≤ r) {a b : Ω} (ha : Moves σ r a) (hb : Moves σ r b) :
    Moves σ r (a * b) := by
  unfold Moves at *
  have e : σ (a * b) - a * b = σ a * (σ b - b) + (σ a - a) * b := by rw [map_mul]; ring
  rw [e, nrm_mul a b]
  refine nrm_add_le_of_le ?_ ?_
  · rw [nrm_mul, nrm_algEquiv]
    calc nrm K a * nrm K (σ b - b) ≤ nrm K a * (r * nrm K b) :=
          mul_le_mul_of_nonneg_left hb (nrm_nonneg _)
      _ = r * (nrm K a * nrm K b) := by ring
  · rw [nrm_mul]
    calc nrm K (σ a - a) * nrm K b ≤ r * nrm K a * nrm K b :=
          mul_le_mul_of_nonneg_right ha (nrm_nonneg _)
      _ = r * (nrm K a * nrm K b) := by ring
end Moves
end GroundTheory.PAdicHodge
