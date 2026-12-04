-- Prove2me | solution 1 for GlobalTheory.SphLabelOps.Reps.sum_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:32:39.159875+00:00
-- url     : https://prove2.me/submissions/029487d9-5404-47d6-8ef9-3fd6031dc397

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_04.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnramBridgeHolds
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DivisorsAtInvDualLabelAndStabilizerMul
import Definitions.hex_8d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletedLatticeBasisAtPrime
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CompletedLatticeIntegralityFacts
import Definitions.hex_9d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsHyperspecialDoubleCosetOfElementaryDivisor
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_c5.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SphericalLabelOperatorsOnHyperspecialFixedVector
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique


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
open GlobalTheory.Hk3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SphLabelOps
variable {G : Type} [Group G]
namespace GlobalTheory.SphLabelOps
namespace Reps
theorem _root_.solution {K : Subgroup G} {g k : G} {R R' : Finset G} (h : Reps K g R) (h' : Reps K g R') (hk : k ∈ K)
    {M : Type} [AddCommMonoid M] (F : G → M) (hF : ∀ x, ∀ l ∈ K, F (x * l) = F x) :
    ∑ γ ∈ R, F (k * γ) = ∑ γ ∈ R', F γ := by
  have mv : ∀ {l x : G}, l ∈ K → (∃ k₁ ∈ K, ∃ k₂ ∈ K, x = k₁ * g * k₂) →
      ∃ k₁ ∈ K, ∃ k₂ ∈ K, l * x = k₁ * g * k₂ := by
    rintro l _ hl ⟨k₁, h₁, k₂, h₂, rfl⟩
    exact ⟨_, mul_mem hl h₁, _, h₂, by group⟩
  have ex := fun γ (hγ : γ ∈ R) => h'.2 _ (mv hk (h.1 γ hγ))
  refine Finset.sum_bij (fun γ hγ => (ex γ hγ).choose) (fun γ hγ => (ex γ hγ).choose_spec.1.1) ?_ ?_ ?_
  · intro a ha b hb e
    have e1 := (ex a ha).choose_spec.1.2
    have e2 := (ex b hb).choose_spec.1.2
    rw [e] at e1
    refine (h.2 b (h.1 b hb)).unique ⟨ha, ?_⟩ ⟨hb, by rw [inv_mul_cancel]; exact one_mem _⟩
    have := mul_mem (inv_mem e1) e2
    convert this using 1
    group
  · intro δ hδ
    obtain ⟨γ, ⟨hγ, e⟩, -⟩ := h.2 _ (mv (inv_mem hk) (h'.1 δ hδ))
    refine ⟨γ, hγ, ((ex γ hγ).choose_spec.2 δ ⟨hδ, ?_⟩).symm⟩
    have := inv_mem e
    convert this using 1
    group
  · intro γ hγ
    have := hF (ex γ hγ).choose _ (ex γ hγ).choose_spec.1.2
    rwa [mul_inv_cancel_left] at this
end Reps
end GlobalTheory.SphLabelOps
