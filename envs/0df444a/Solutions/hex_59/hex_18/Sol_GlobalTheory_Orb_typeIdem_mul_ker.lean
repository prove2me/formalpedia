-- Prove2me | solution 1 for GlobalTheory.Orb.typeIdem_mul_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:19:16.528812+00:00
-- url     : https://prove2.me/submissions/a47c94af-4068-4900-9224-170a681c48ab

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralIdempotentIrreducibleCharacterProps
import Definitions.hex_f4.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ContinuousOfMemCcSmooth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.SplitWeil
open scoped ENNReal NNReal Topology Pointwise ComplexConjugate ContDiff InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {G Q W : Type} [Group G] [Group Q] [AddCommGroup W] [Module ℂ W] [MeasurableSpace G] (μ : Measure G)
  {K : Subgroup G} (r : K →* Q) (τ : Representation ℂ Q W)
namespace GlobalTheory.Orb
theorem _root_.solution {k : K} (hk : r k = 1) (g : G) :
    typeIdem μ r τ (k * g) = typeIdem μ r τ g ∧ typeIdem μ r τ (g * k) = typeIdem μ r τ g := by
  by_cases h : g ∈ K
  · have h1 := typeIdem_coe μ r τ (k * ⟨g, h⟩)
    have h2 := typeIdem_coe μ r τ (⟨g, h⟩ * k)
    rw [map_mul, hk] at h1 h2
    rw [one_mul] at h1
    rw [mul_one] at h2
    exact ⟨h1.trans (typeIdem_coe μ r τ ⟨g, h⟩).symm, h2.trans (typeIdem_coe μ r τ ⟨g, h⟩).symm⟩
  · rw [typeIdem_of_notMem μ r τ h, typeIdem_of_notMem, typeIdem_of_notMem]
    · exact ⟨rfl, rfl⟩
    · rwa [K.mul_mem_cancel_right k.2]
    · rwa [K.mul_mem_cancel_left k.2]
end GlobalTheory.Orb
