-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.isHilbertSchmidt_integrated_rightRegularRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:26.734611+00:00
-- url     : https://prove2.me/submissions/ef4c2b77-b737-4621-b464-f3875a765c38

import Mathlib
import Definitions.hex_67.hex_a7.Def_GroundTheory_AutomorphicForms_QuotientRightRegular
import Definitions.hex_df.hex_18.Def_GroundTheory_AutomorphicForms_HilbertSchmidtKernel
import Definitions.hex_c3.hex_0f.Def_GroundTheory_AutomorphicForms_HilbertSchmidtCompact
import Definitions.hex_64.hex_93.Def_GroundTheory_AutomorphicForms_DiscreteSpectrumAbstract
import Definitions.hex_b6.hex_a5.Def_GroundTheory_AutomorphicForms_QuotientKernel
import Theorems.hex_c8.hex_53.Thm_GroundTheory_Automorphic_RightCosetSpace_isHilbertSchmidt_kernelOperator
import Theorems.hex_ad.hex_f3.Thm_GroundTheory_Automorphic_RightCosetSpace_integrated_rightRegularRep_eq_kernelOperator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Filter Set Function
open scoped ENNReal InnerProductSpace ComplexConjugate Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RightCosetSpace
variable {G : Type*} [Group G] [TopologicalSpace G] (Γ : Subgroup G)
variable [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] [DiscreteTopology Γ]
variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
variable [CompactSpace (RightCosetSpace Γ)]
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ) :
    IsHilbertSchmidt ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f)) := by
  rw [integrated_rightRegularRep_eq_kernelOperator]
  exact isHilbertSchmidt_kernelOperator Γ μ f
end GroundTheory.Automorphic.RightCosetSpace
