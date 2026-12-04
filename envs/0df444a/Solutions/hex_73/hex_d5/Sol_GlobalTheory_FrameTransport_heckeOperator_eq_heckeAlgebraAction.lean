-- Prove2me | solution 1 for GlobalTheory.FrameTransport.heckeOperator_eq_heckeAlgebraAction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:36.381871+00:00
-- url     : https://prove2.me/submissions/21a86a60-1601-4dd7-967e-84e81ee7df7e

import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_7f.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InstCMHostS
import Definitions.hex_5c.hex_27.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsRow
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_11.hex_9a.Def_Formalism_LocalToGlobal_Divisibility_TrivialExtensionSideWellFormed
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Definitions.hex_b6.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryMatchingLatticesMatchesSphericalOps
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_36.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardFramesMatchCompletedLatticesAtPrimeStatement
import Definitions.hex_1b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceIdempotentSmulMemCompletedSelfDualLatticeStatement
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalEigenvaluesIndependentOfStandardFrame
import Theorems.hex_b0.hex_26.Thm_GlobalTheory_FrameTransport_pre_psi
import Theorems.hex_d0.hex_7f.Thm_GlobalTheory_FrameTransport_psi_pre
import Theorems.hex_e6.hex_43.Thm_GlobalTheory_FrameTransport_pre_of_not_mem
import Theorems.hex_03.hex_7f.Thm_GlobalTheory_FrameTransport_sphOp_sub_GfC
import Theorems.hex_49.hex_e3.Thm_GlobalTheory_FrameTransport_heckeOperator_apply
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_be.hex_17.Thm_GlobalTheory_SphLabelOps_label_operators


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Hk3 (Core Good IsSF SchurAll TwoSided FixAll EEc Wcc eH IsLab HoweUnram SphOp hyp)
open GlobalTheory.StdFrame (StdPsi)
attribute [local instance] Formalism.IndefR.principalLevelFrame.instCMHostI
noncomputable section
open GlobalTheory GlobalTheory.FrameTransport
variable {D : D7}
variable {V V' : HSp D} {n : ℕ} {hF : D.host.F = maximalRealSubfield D.host.E}
    {Q : principalLevelFrame.RowPsi V n} {Q' : principalLevelFrame.RowPsi V' n}
namespace GlobalTheory.FrameTransport
theorem _root_.solution {Pr : Pl D.host.E} {d : List ℤ} {R : Finset (GA D V')}
    (hR : SphOp V' Pr d R) (x : Formalism.AUTREP.GAf D.host.E n → ℂ)
    (hx : ∀ κ, Q'.ψ κ ∈ hyp V' Pr → Formalism.L2.NG.rt D.host.E n κ x = x) :
    principalLevelFrame.Hecke₃ Q' R x = fun h => GlobalTheory.Hk3.opOf (rreg V') Pr (Finsupp.single d 1) (fun g => x (principalLevelFrame.pre Q' g)) (Q'.ψ h) := by
  have hu : ∀ k ∈ hyp V' Pr, rreg V' k (fun g => x (principalLevelFrame.pre Q' g)) = fun g => x (principalLevelFrame.pre Q' g) := by
    intro k hk
    have hkf : k ∈ GfC V' := hk.1.1
    obtain ⟨c, rfl⟩ := Q'.onto k hkf
    funext g
    show x (principalLevelFrame.pre Q' (g * Q'.ψ c)) = x (principalLevelFrame.pre Q' g)
    by_cases hg : g ∈ GfC V'
    · obtain ⟨g0, rfl⟩ := Q'.onto g hg
      rw [← map_mul, pre_psi, pre_psi]
      exact congrFun (hx c hk) g0
    · have hgk : g * Q'.ψ c ∉ GfC V' := fun h' => hg (by
        have : g = g * Q'.ψ c * (Q'.ψ c)⁻¹ := by group
        rw [this]; exact mul_mem h' (inv_mem hkf))
      rw [pre_of_not_mem Q' hg, pre_of_not_mem Q' hgk]
  have key := ((GlobalTheory.SphLabelOps.label_operators V' Pr).1 d R hR).2 (GA D V' → ℂ) (rreg V')
    (fun g => x (principalLevelFrame.pre Q' g)) hu
  funext h
  rw [← key, heckeOperator_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  show x (h * principalLevelFrame.pre Q' γ) = x (principalLevelFrame.pre Q' (Q'.ψ h * γ))
  rw [← psi_pre Q' (sphOp_sub_GfC hR γ hγ), ← map_mul, pre_psi, pre_psi]
end GlobalTheory.FrameTransport
