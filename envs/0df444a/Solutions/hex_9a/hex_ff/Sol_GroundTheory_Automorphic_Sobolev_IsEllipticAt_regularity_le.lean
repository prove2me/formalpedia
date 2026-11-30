-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.IsEllipticAt.regularity_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:13:52.758548+00:00
-- url     : https://prove2.me/submissions/2c4e4dbe-d1d8-4477-973f-312f595ad90e

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
import Theorems.hex_56.hex_c1.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_add
import Theorems.hex_a9.hex_c0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_add
import Theorems.hex_d9.hex_65.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_mono
import Theorems.hex_57.hex_27.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_zero
import Theorems.hex_39.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_add
import Theorems.hex_21.hex_04.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_exists_regularity_radius
import Theorems.hex_e1.hex_02.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_hasOrder_comm
import Theorems.hex_1f.hex_23.Thm_GroundTheory_Automorphic_Sobolev_IsEllipticAt_isLocal
import Theorems.hex_8e.hex_bc.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_add
import Theorems.hex_92.hex_a3.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_zero
import Theorems.hex_0f.hex_c5.Thm_GroundTheory_Automorphic_Sobolev_OpBound_add
import Theorems.hex_85.hex_ad.Thm_GroundTheory_Automorphic_Sobolev_OpBound_mono
import Theorems.hex_34.hex_1f.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_convolutionCLM
import Theorems.hex_ae.hex_a7.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_lineDerivCLM
import Theorems.hex_ea.hex_2b.Thm_GroundTheory_Automorphic_Sobolev_SobolevSpace_toDistribution_sub
import Theorems.hex_f5.hex_ca.Thm_GroundTheory_Automorphic_Sobolev_bumpG_eq_one
import Theorems.hex_e6.hex_26.Thm_GroundTheory_Automorphic_Sobolev_comm_apply
import Theorems.hex_a4.hex_1b.Thm_GroundTheory_Automorphic_Sobolev_dualEquiv_apply
import Theorems.hex_e1.hex_4e.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_neg
import Theorems.hex_e6.hex_00.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_smulLeftCLM_compl
import Theorems.hex_85.hex_e0.Thm_GroundTheory_Automorphic_Sobolev_isVanishingOn_smulLeftCLM_sub
import Theorems.hex_e0.hex_82.Thm_GroundTheory_Automorphic_Sobolev_memSobolev_smulLeft
import Theorems.hex_9f.hex_11.Thm_GroundTheory_Automorphic_Sobolev_smulLeftCLM_eq_zero_of_isVanishingOn
import Theorems.hex_75.hex_62.Thm_GroundTheory_Automorphic_Sobolev_tsupport_bumpG
import Theorems.hex_09.hex_db.Thm_P2M_GroundTheory_Automorphic_Sobolev_HasOrder_memSobolev__a085548ee20d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_convolutionCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_lineDerivCLM
attribute [local simp] GroundTheory.Automorphic.Sobolev.SobolevSpace.toDistribution_sub
attribute [local simp] GroundTheory.Automorphic.Sobolev.dualEquiv_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
namespace IsEllipticAt
theorem _root_.solution {T : 𝓢'(E, ℂ) →L[ℂ] 𝓢'(E, ℂ)} {m : ℕ} {x₀ : E}
    (hT : IsEllipticAt T m x₀) (hm : 1 ≤ m) :
    ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, ∀ (u : 𝓢'(E, ℂ)) (s₀ : ℝ), MemSobolev s₀ 2 u → ∀ F : 𝓢'(E, ℂ),
      (∀ t, MemSobolev t 2 F) → Distribution.IsVanishingOn (T u - F) (Metric.ball x₀ δ') →
      ∀ ψ : 𝓢(E, ℂ), tsupport (ψ : E → ℂ) ⊆ Metric.ball x₀ δ' →
        ∀ t, MemSobolev t 2 (smulLeftCLM ℂ (ψ : E → ℂ) u) := by
  obtain ⟨δ, hδ, hstep⟩ := hT.exists_regularity_radius hm
  refine ⟨δ, hδ, fun δ' ⟨hδ'0, hδ'δ⟩ u s₀ hu F hF hTF ↦ ?_⟩
  have claim : ∀ j : ℕ, ∀ ψ : 𝓢(E, ℂ), tsupport (ψ : E → ℂ) ⊆ Metric.ball x₀ δ' →
      MemSobolev (s₀ + j) 2 (smulLeftCLM ℂ (ψ : E → ℂ) u) := by
    intro j
    induction j with
    | zero => intro ψ _; simpa using memSobolev_smulLeft ψ hu
    | succ j ih =>
      intro ψ hψ
      obtain ⟨ρ, ⟨hρ0, hρδ⟩, hsub⟩ := exists_pos_lt_subset_ball hδ'0 (isClosed_tsupport _) hψ
      have hr₁ : 0 < (2 * ρ + δ') / 3 := by linarith
      have hr₁R : (2 * ρ + δ') / 3 < (ρ + 2 * δ') / 3 := by linarith
      set ψ₁ := bumpG x₀ hr₁ hr₁R
      have hψ₁ : tsupport (ψ₁ : E → ℂ) ⊆ Metric.ball x₀ δ' := by
        refine (tsupport_bumpG x₀ hr₁ hr₁R).trans fun x hx ↦ ?_
        rw [Metric.mem_closedBall] at hx; rw [Metric.mem_ball]; linarith
      set w := smulLeftCLM ℂ (ψ : E → ℂ) u
      have hw : MemSobolev (s₀ + j) 2 w := ih ψ hψ
      have hvan : Distribution.IsVanishingOn w (Metric.closedBall x₀ ρ)ᶜ :=
        (isVanishingOn_smulLeftCLM_compl ψ.hasTemperateGrowth u).mono
          (Set.compl_subset_compl.2 (hsub.trans Metric.ball_subset_closedBall))
      have hψT : smulLeftCLM ℂ (ψ : E → ℂ) (T u) = smulLeftCLM ℂ (ψ : E → ℂ) F := by
        have h0 := smulLeftCLM_eq_zero_of_isVanishingOn ψ.hasTemperateGrowth hTF hψ
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      have hψψ₁ : smulLeftCLM ℂ (ψ : E → ℂ) (smulLeftCLM ℂ (ψ₁ : E → ℂ) u) =
          smulLeftCLM ℂ (ψ : E → ℂ) u := by
        have hfun : ((ψ₁ : E → ℂ) * (ψ : E → ℂ)) = (ψ : E → ℂ) := by
          ext x
          simp only [Pi.mul_apply]
          by_cases hx : ψ x = 0
          · rw [hx, mul_zero]
          · rw [bumpG_eq_one x₀ hr₁ hr₁R, one_mul]
            have := hsub (subset_tsupport _ hx)
            rw [Metric.mem_ball] at this; rw [Metric.mem_closedBall]; linarith
        rw [smulLeftCLM_smulLeftCLM_apply ψ₁.hasTemperateGrowth ψ.hasTemperateGrowth, hfun]
      have hcomm : comm T ψ u = comm T ψ (smulLeftCLM ℂ (ψ₁ : E → ℂ) u) := by
        have hz1 : smulLeftCLM ℂ (ψ : E → ℂ) (u - smulLeftCLM ℂ (ψ₁ : E → ℂ) u) = 0 := by
          rw [map_sub, hψψ₁, sub_self]
        have hz2 : Distribution.IsVanishingOn (u - smulLeftCLM ℂ (ψ₁ : E → ℂ) u)
            (Metric.ball x₀ ((2 * ρ + δ') / 3)) := by
          have := isVanishingOn_smulLeftCLM_sub ψ₁.hasTemperateGrowth
            (V := Metric.ball x₀ ((2 * ρ + δ') / 3))
            (fun x hx ↦ bumpG_eq_one x₀ hr₁ hr₁R (Metric.ball_subset_closedBall hx)) u
          have h2 := isVanishingOn_neg this
          rwa [neg_sub] at h2
        have hz3 : smulLeftCLM ℂ (ψ : E → ℂ) (T (u - smulLeftCLM ℂ (ψ₁ : E → ℂ) u)) = 0 :=
          smulLeftCLM_eq_zero_of_isVanishingOn ψ.hasTemperateGrowth
            (hT.isLocal _ Metric.isOpen_ball _ hz2)
            (hsub.trans (Metric.ball_subset_ball (by linarith)))
        have : comm T ψ (u - smulLeftCLM ℂ (ψ₁ : E → ℂ) u) = 0 := by
          rw [comm_apply, hz1, map_zero, hz3, sub_zero]
        rw [map_sub, sub_eq_zero] at this
        exact this
      have hTw : MemSobolev (s₀ + j - m + 1) 2 (T w) := by
        have e : T w = smulLeftCLM ℂ (ψ : E → ℂ) F + comm T ψ (smulLeftCLM ℂ (ψ₁ : E → ℂ) u) := by
          rw [← hcomm, ← hψT, comm_apply]; abel
        rw [e]
        refine (memSobolev_smulLeft ψ (hF _)).add ?_
        exact (hT.hasOrder_comm ψ).memSobolev' (by ring) (ih ψ₁ hψ₁)
      have := hstep (s₀ + j) w hw ⟨ρ, hρδ.trans_le hδ'δ, hvan⟩ hTw
      simpa [add_assoc] using this
  intro ψ hψ t
  have hj : t ≤ s₀ + (⌈t - s₀⌉₊ : ℕ) := by
    have := Nat.le_ceil (t - s₀); linarith
  exact (claim _ ψ hψ).mono hj
end IsEllipticAt
end GroundTheory.Automorphic.Sobolev
