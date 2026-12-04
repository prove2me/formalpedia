-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CovolIdx.covol_commens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T00:57:24.648473+00:00
-- url     : https://prove2.me/submissions/8bec2936-b230-482e-a2f4-6969072c31bf

import Mathlib
import Definitions.hex_68.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FormAll
import Definitions.hex_84.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CovolIdx
import Theorems.hex_f8.hex_f8.Thm_Formalism_L2_SG_Pf_CovolIdx_fd_sub
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CovolIdx
variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
namespace Formalism.L2.SG.Pf.CovolIdx
theorem _root_.solution (μ : Measure G) (R : Set G) (hR : μ Rᶜ = 0) (A B : Subgroup G) [Countable A] [Countable B]
    (hinvA : ∀ s ∈ A, μ.map (fun x => s * x) = μ) (hinvB : ∀ s ∈ B, μ.map (fun x => s * x) = μ)
    (hAR : ∀ s ∈ A, ∀ r ∈ R, s * r ∈ R) (hBR : ∀ s ∈ B, ∀ r ∈ R, s * r ∈ R)
    (KA KB : Set G) (hKA : MeasurableSet KA) (hKB : MeasurableSet KB)
    (hKAu : ∀ r ∈ R, ∃! s, s ∈ A ∧ s * r ∈ KA) (hKBu : ∀ r ∈ R, ∃! s, s ∈ B ∧ s * r ∈ KB)
    (hfinA : B.relIndex A ≠ 0) (hfinB : A.relIndex B ≠ 0) :
    μ KA * (B.relIndex A : ℝ≥0∞) = μ KB * (A.relIndex B : ℝ≥0∞) := by
  classical
  obtain ⟨K1, hK1m, hK1u, hK1μ⟩ := fd_sub μ R hR A B hinvA hAR KA hKA hKAu hfinA
  obtain ⟨K2, hK2m, hK2u, hK2μ⟩ := fd_sub μ R hR B A hinvB hBR KB hKB hKBu hfinB
  rw [inf_comm] at hK2u
  haveI : Countable ↥(A ⊓ B) :=
    Function.Injective.countable (Subgroup.inclusion_injective (inf_le_left : A ⊓ B ≤ A))
  letI : MeasurableSpace ↥(A ⊓ B) := ⊤
  haveI : MeasurableSMul ↥(A ⊓ B) G :=
    { measurable_const_smul := fun c => measurable_const_mul (c : G)
      measurable_smul_const := fun _ => measurable_from_top }
  haveI : SMulInvariantMeasure ↥(A ⊓ B) G μ := ⟨fun c s hs => by
    show μ ((fun x => (c : G) * x) ⁻¹' s) = μ s
    rw [← Measure.map_apply (measurable_const_mul _) hs, hinvA _ c.2.1]⟩
  have hRa : ∀ᵐ x ∂μ, x ∈ R := ae_iff.mpr hR
  have mkfd : ∀ K : Set G, MeasurableSet K → (∀ r ∈ R, ∃! s, s ∈ A ⊓ B ∧ s * r ∈ K) →
      IsFundamentalDomain ↥(A ⊓ B) K μ := by
    intro K hK hu
    refine ⟨hK.nullMeasurableSet, ?_, ?_⟩
    · filter_upwards [hRa] with x hx
      obtain ⟨s, ⟨hs, hsK⟩, -⟩ := hu x hx
      exact ⟨⟨s, hs⟩, hsK⟩
    · intro g h hgh
      show μ (((fun x => g • x) '' K) ∩ ((fun x => h • x) '' K)) = 0
      refine measure_mono_null (?_ : _ ⊆ Rᶜ) hR
      intro y hy hyR
      apply hgh
      obtain ⟨x1, hx1, e1⟩ := hy.1
      obtain ⟨x2, hx2, e2⟩ := hy.2
      have k1 : (g : G)⁻¹ * y ∈ K := by
        rw [← e1]
        show (g : G)⁻¹ * ((g : G) * x1) ∈ K
        rw [inv_mul_cancel_left]
        exact hx1
      have k2 : (h : G)⁻¹ * y ∈ K := by
        rw [← e2]
        show (h : G)⁻¹ * ((h : G) * x2) ∈ K
        rw [inv_mul_cancel_left]
        exact hx2
      have e := (hu y hyR).unique ⟨(A ⊓ B).inv_mem g.2, k1⟩ ⟨(A ⊓ B).inv_mem h.2, k2⟩
      exact Subtype.ext (inv_injective e)
  have key : μ K1 = μ K2 := (mkfd K1 hK1m hK1u).measure_eq (mkfd K2 hK2m hK2u)
  rw [mul_comm, ← hK1μ, key, hK2μ, mul_comm]
end Formalism.L2.SG.Pf.CovolIdx
