-- Prove2me | solution 1 for GlobalTheory.T.full_rank_bilinear_invariant_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T09:58:15.7965+00:00
-- url     : https://prove2.me/submissions/f1e9fb41-98a5-47d0-84f6-72257958f420

import Mathlib
import Definitions.hex_e5.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScaling
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_43.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankBilinearInvariantScalingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_NormalCore_pv_transport
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (ν : kˣ →* ℂˣ) (Bf : fullRk k n d →ₗ[ℂ] fullRk k n d →ₗ⋆[ℂ] ℂ), (∀ (g : GL (Fin n) k) (Ψ₁ Ψ₁' Ψ₂ : fullRk k n d), Ψ₁'.1 = lact ν g Ψ₁.1 → Bf Ψ₁' Ψ₂ = Bf Ψ₁ Ψ₂) → (∀ h : GL (Fin d) k, ∃ m : ℝ, 0 < m ∧ ∀ Ψ₁ Ψ₁' Ψ₂ Ψ₂' : fullRk k n d, Ψ₁'.1 = (fun Y => Ψ₁.1 (Y * h.1)) → Ψ₂'.1 = (fun Y => Ψ₂.1 (Y * h.1)) → (m : ℂ) * Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂) → ∀ (g : GL (Fin n) k) (h : GL (Fin d) k) (B₁ B₂ : Set (Matrix (Fin n) (Fin d) k)), ∃ r : ℝ, 0 < r ∧ pv Bf {Y | (g.1)ᵀ * Y * h.1 ∈ B₁} {Y | Y * h.1 ∈ B₂} = (r : ℂ) * ((ν (gdet g) : ℂ) * apow (gdet g) ((d : ℂ) / 2))⁻¹ * pv Bf B₁ B₂ := by
  first | exact @GlobalTheory.NormalCore.pv_transport | exact GlobalTheory.NormalCore.pv_transport | (intros; apply GlobalTheory.NormalCore.pv_transport <;> assumption)
end _root_.GlobalTheory.T
