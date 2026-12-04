-- Prove2me | solution 1 for P2M_GlobalTheory_Cusp_Stages_constTermOn_eq__5144c5bd9bac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:23:50.300706+00:00
-- url     : https://prove2.me/submissions/57c43c0d-cf98-4e26-97d3-fbfda8fb251d

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_93.hex_41.Thm_GlobalTheory_AutomorphicL2Unitary_integral_quotMeasure
import Theorems.hex_23.hex_6d.Thm_GlobalTheory_Cusp_probMeasure_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] {Γ N N' : Subgroup G} [DiscreteTopology Γ] [LocallyCompactSpace N]
  [LocallyCompactSpace N']
namespace GlobalTheory.Cusp.Stages
theorem _root_.solution {μ : Measure N} [μ.IsHaarMeasure] {𝓕 : Set N} (h : IsFundamentalDomain (Γ.subgroupOf N) 𝓕 μ)
    {φ : G → ℂ} {x : G} (hφ : LeftInv (Γ.subgroupOf N) fun n : N => φ (n * x)) :
    constTermOn Γ N φ x = (μ.real 𝓕)⁻¹ • ∫ n in 𝓕, φ (n * x) ∂μ := by
  rw [constTermOn, probMeasure_eq μ, integral_smul_measure, quotMeasure_univ h, integral_quotMeasure h,
    ENNReal.toReal_inv, measureReal_def]
  exact congrArg _ (integral_congr_ae (.of_forall hφ.descend_mk))
end GlobalTheory.Cusp.Stages
