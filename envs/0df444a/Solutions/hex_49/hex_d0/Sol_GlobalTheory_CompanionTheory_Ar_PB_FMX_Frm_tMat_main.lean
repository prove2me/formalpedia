-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm.tMat_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:58:43.64493+00:00
-- url     : https://prove2.me/submissions/b636aa13-bfb1-4930-8918-9a45544d068a

import Mathlib
import Definitions.hex_8d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_DetMemSubring
import Definitions.hex_c6.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TMatBlockDiagDetFactors
import Theorems.hex_a3.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_omBlock_tMat
import Theorems.hex_2e.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_wBlock_tMat
import Theorems.hex_fe.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_FMX_Frm_isBlockDiag_tMat
import Theorems.hex_45.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_det_eq_blocks
import Theorems.hex_e9.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_PB_minorIJ_omIdx
import Theorems.hex_74.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_PB_minorIJ_wIdx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FMX GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
variable {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
theorem _root_.solution {Ψ : Type} {p q : ℕ} {Ω : Type} [Field Ω]
    (Ts : ∀ s, Matrix (Fin (rk Ψ p q s)) (Fin (rk Ψ p q s)) Ω) (τ : Ψ) :
    IsBlockDiag p (tMat Ts τ) ∧ (tMat Ts τ).det = (Ts (.inr τ)).det * (Ts (.inl τ)).det ∧
      ∀ i : Fin (p + q), detFac p i (tMat Ts τ) =
        (if p ≤ (i : ℕ) + 1 then (Ts (.inl τ)).det else 1) * (if (i : ℕ) + 1 = p + q then (Ts (.inr τ)).det else 1) := by
  refine ⟨isBlockDiag_tMat Ts τ, ?_, fun i => ?_⟩
  · have h := (isBlockDiag_tMat Ts τ).det_eq_blocks
    rw [omBlock_tMat, wBlock_tMat] at h
    exact h
  · have h1 : minorIJ (tMat Ts τ) (wIdx (p + q) p) (wIdx (p + q) p) = (Ts (.inl τ)).det := by
      rw [minorIJ_wIdx, wBlock_tMat]
      rfl
    have h2 : minorIJ (tMat Ts τ) (omIdx (p + q) p) (omIdx (p + q) p) = (Ts (.inr τ)).det := by
      rw [minorIJ_omIdx, omBlock_tMat]
      rfl
    rw [detFac, h1, h2]
end GlobalTheory.CompanionTheory.Ar.PB.FMX.Frm
