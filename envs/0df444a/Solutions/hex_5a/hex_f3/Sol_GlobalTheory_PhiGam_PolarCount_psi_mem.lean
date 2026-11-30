-- Prove2me | solution 1 for GlobalTheory.PhiGam.PolarCount.psi_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:22:26.824521+00:00
-- url     : https://prove2.me/submissions/41b48a93-c806-4d40-a372-1b12c3d4353c

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GammaConditionShiftAndDivVariableMemStatement
import Definitions.hex_95.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityLaurentShiftEqSumSenStatement
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_7d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PolarPartFinrankAddSenWeightsLeRank
import Theorems.hex_f4.hex_fb.Thm_GlobalTheory_PhiGam_PolarCount_coe_smul
import Theorems.hex_47.hex_a5.Thm_GlobalTheory_PhiGam_PolarCount_mem_sh

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.PolarCount
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam Module
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V] [IsScalarTower k k⟦X⟧ V]
namespace GlobalTheory.PhiGam.PolarCount
theorem _root_.solution (f ψ : V →ₗ[k] V) (ψ0 : k⸨X⸩ →ₗ[k] k⸨X⸩) (h : ∀ (a : k⸨X⸩) x, ψ (a • f x) = ψ0 a • x) (a : ℤ)
    (h0 : ∀ b : k⟦X⟧, ∃ c : k⟦X⟧, (c : k⸨X⸩) = ψ0 (vv k ^ a * (b : k⸨X⸩))) (N : Submodule k⟦X⟧ V)
    {y : V} (hy : y ∈ sh a (pull f N)) : ψ y ∈ N := by
  obtain ⟨z, hz, rfl⟩ := mem_sh.1 hy
  suffices H : ∀ b : k⟦X⟧, ψ (vv k ^ a • b • z) ∈ N by simpa using H 1
  clear hy
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    intro b
    obtain ⟨c, hc⟩ := h0 b
    rw [← coe_smul, smul_smul, h, ← hc, coe_smul]
    exact N.smul_mem _ hx
  | zero => intro b; simp
  | add x y _ _ hx hy => intro b; rw [smul_add, smul_add, map_add]; exact N.add_mem (hx b) (hy b)
  | smul c x _ hx => intro b; rw [smul_smul b c]; exact hx _
end GlobalTheory.PhiGam.PolarCount
