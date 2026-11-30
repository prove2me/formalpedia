-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AnForm.PshLocal.isPsh_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:56:45.054068+00:00
-- url     : https://prove2.me/submissions/ed1ebc20-daa4-48e0-a638-4c3915f6a0db

import Mathlib
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_f8.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PPshLocal
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AnForm GlobalTheory.CompanionTheory.AnForm.PshLocal
open Filter Topology ReciprocityTheory.AnForm.A
namespace GlobalTheory.CompanionTheory.AnForm.PshLocal
theorem _root_.solution {n : ℕ} {V W : Set (Fin n → ℂ)} {φ : (Fin n → ℂ) → ℝ} (hWV : W ⊆ V)
    (h : IsPsh V φ) : IsPsh W φ := by
  unfold ReciprocityTheory.AnForm.A.IsPsh at h ⊢
  obtain ⟨hu, hm⟩ := h
  exact ⟨hu.mono hWV, fun z w hzw => hm z w fun ζ hζ => hWV (hzw ζ hζ)⟩
end GlobalTheory.CompanionTheory.AnForm.PshLocal
