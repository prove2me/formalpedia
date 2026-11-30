-- Prove2me | solution 1 for GroundTheory.Automorphic.RightCosetSpace.hasSum_orbitalIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:34:28.224647+00:00
-- url     : https://prove2.me/submissions/e73f74cd-1bad-45f3-9dd0-b92c6007ac96

import Mathlib
import Definitions.hex_51.hex_c4.Def_GroundTheory_AutomorphicForms_KernelTrace
import Definitions.hex_3e.hex_39.Def_GroundTheory_AutomorphicForms_TraceFormulaConvolution
import Definitions.hex_5a.hex_8a.Def_GroundTheory_AutomorphicForms_TraceFormulaGeometric
import Theorems.hex_be.hex_d9.Thm_GroundTheory_Automorphic_RightCosetSpace_hasSum_integral_conj
import Theorems.hex_95.hex_90.Thm_GroundTheory_Automorphic_RightCosetSpace_hasSum_integral_conj_isConj
import Theorems.hex_e4.hex_4b.Thm_GroundTheory_Automorphic_RightCosetSpace_mk_conjClassRep
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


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
namespace GroundTheory.Automorphic.RightCosetSpace
theorem _root_.solution (f : CompactlySupportedContinuousMap G ℂ)
    (hf : IsTraceClass ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f))) :
    HasSum (fun c : ConjClasses Γ =>
        ∫ x, conjOrbitFun (centralizerIn Γ ((conjClassRep c : Γ) : G))
          (centralizerIn_le_centralizer Γ _) f x
          ∂quotientMeasure (centralizerIn Γ ((conjClassRep c : Γ) : G)) μ)
      (trace ((rightRegularRep Γ μ).integrated μ (UnitaryRep.ccToL1 μ f))) := by
  have h := hasSum_integral_conj Γ μ f hf
  rw [← (Equiv.sigmaFiberEquiv (ConjClasses.mk : Γ → ConjClasses Γ)).hasSum_iff] at h
  refine h.sigma fun c => ?_
  let e : {γ' : Γ // IsConj (conjClassRep c) γ'} ≃ {γ' : Γ // ConjClasses.mk γ' = c} :=
    Equiv.subtypeEquivRight fun γ' => by
      have hc := mk_conjClassRep c
      constructor
      · intro h'
        rw [← hc]
        exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_comm.1 h')
      · intro h'
        rw [← hc] at h'
        exact isConj_comm.1 (ConjClasses.mk_eq_mk_iff_isConj.1 h')
  have h2 := hasSum_integral_conj_isConj Γ μ f (conjClassRep c)
  rw [← e.symm.hasSum_iff] at h2
  convert h2 using 1
  all_goals rfl
end GroundTheory.Automorphic.RightCosetSpace
