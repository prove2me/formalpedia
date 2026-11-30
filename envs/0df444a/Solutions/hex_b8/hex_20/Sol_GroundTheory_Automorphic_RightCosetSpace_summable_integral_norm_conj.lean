-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.summable_integral_norm_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:49:48.86614+00:00
-- url     : https://prove2.me/submissions/00845e97-3e86-41a2-89b6-4b28340b4478

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_97.hex_3f.Thm_GroundTheory_Automorphic_RightCosetSpace_measure_fundamentalDomain_lt_top
import Theorems.hex_2a.hex_91.Thm_GroundTheory_Automorphic_RightCosetSpace_summable_norm_conj
import Theorems.hex_ae.hex_48.Thm_GroundTheory_Automorphic_RightCosetSpace_exists_bound_tsum_norm_conj
import Theorems.hex_4e.hex_03.Thm_GroundTheory_Automorphic_RightCosetSpace_integrableOn_conj
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]
variable (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
variable [CompactSpace (RightCosetSpace Γ)]
omit [μ.IsMulRightInvariant]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ) :
    Summable fun γ : Γ => ∫ x in fundamentalDomain Γ, ‖f (x⁻¹ * γ * x)‖ ∂μ := by
  obtain ⟨M, hM⟩ := exists_bound_tsum_norm_conj Γ f
  have hD := (measure_fundamentalDomain_lt_top Γ μ).ne
  refine summable_of_sum_le (c := μ.real (fundamentalDomain Γ) * M)
    (fun γ => integral_nonneg fun _ => norm_nonneg _) fun S => ?_
  rw [← integral_finsetSum S (fun γ _ => (integrableOn_conj μ f γ hD).norm)]
  calc ∫ x in fundamentalDomain Γ, ∑ γ ∈ S, ‖f (x⁻¹ * γ * x)‖ ∂μ
      ≤ ∫ x in fundamentalDomain Γ, M ∂μ := by
        refine setIntegral_mono (integrable_finsetSum S fun γ _ => (integrableOn_conj μ f γ hD).norm)
          (integrableOn_const hD) fun x => ?_
        exact ((summable_norm_conj Γ f x).sum_le_tsum S (fun _ _ => norm_nonneg _)).trans (hM x)
    _ = μ.real (fundamentalDomain Γ) * M := by rw [setIntegral_const, smul_eq_mul]
end GroundTheory.Automorphic.RightCosetSpace
