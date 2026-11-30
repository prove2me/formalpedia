-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.InjG.eq_zero_of_hw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:23:37.137932+00:00
-- url     : https://prove2.me/submissions/10639ed0-a199-4f46-a4bf-42121d5629aa

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantIntertwinesDualStatement
import Definitions.hex_74.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHom
import Theorems.hex_7f.hex_99.Thm_GlobalTheory_CompanionTheory_RealCountG_InjG_dual_entry_mem
import Theorems.hex_5e.hex_3a.Thm_GlobalTheory_CompanionTheory_RealCountG_InjG_dual_weight
import Theorems.hex_99.hex_16.Thm_GlobalTheory_CompanionTheory_RealCountG_InjG_exists_stable_compl
import Theorems.hex_f5.hex_83.Thm_GlobalTheory_CompanionTheory_RealCountG_InjG_exists_hw_image
import Theorems.hex_4c.hex_1d.Thm_GlobalTheory_T_invariant_intertwines_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory.CompanionTheory.RealCount.InjHw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.InjG
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RealCountG.InjG
theorem _root_.solution : ∀ {n : ℕ} (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E1 E2 : Fin n → Fin n → Module.End ℂ V) (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)), IsPair E1 E2 →
    IsDerivK σ (kF E1 E2) → ∀ (E : KMod n) (G : Fin n → Fin n → Module.End ℂ (E.V →L[ℂ] ℂ)), IsDualFam E G →
    (⨆ μ, wtDual E μ) = ⊤ → ∀ M : Finset (Fin n → ℤ),
    (∀ (ν : Fin n → ℤ) (v : V), v ≠ 0 → v ∈ hwSp E1 E2 (wtR ν) → wtDual E ν ≠ ⊥ → ν ∈ M) →
    ∀ t ∈ invA σ E, (∀ μ ∈ M, ∀ ξ ∈ hwOf G (wtR μ), t ξ = 0) → t = 0 := by
  intro n V _ _ E1 E2 σ hP hK E G hG htop M hM t ht hzero
  by_contra ht0
  obtain ⟨μ, ξ, hξ, hv, hhw⟩ := exists_hw_image E1 E2 σ hP hK E htop t ht ht0
  have hKs : ∀ k, ∀ η ∈ LinearMap.ker t, η ∘L E.ρ k⁻¹ ∈ LinearMap.ker t := by
    intro k η hη
    rw [LinearMap.mem_ker] at hη ⊢
    rw [ht k η, hη, map_zero]
  obtain ⟨N, hNs, hdisj, hsum⟩ := exists_stable_compl E (LinearMap.ker t) hKs
  obtain ⟨x, hx, y, hy, hxy⟩ := hsum ξ
  have hty : t y = t ξ := by
    rw [hxy, map_add, LinearMap.mem_ker.1 hx, zero_add]
  have hyw : y ∈ wtDual E μ := by
    intro k z hk
    have h1 := hξ k z hk
    rw [hxy, ContinuousLinearMap.add_comp, smul_add] at h1
    set c : ℂ := ∏ a, z a ^ μ a
    have hx1 : x ∘L E.ρ k⁻¹ - c • x ∈ LinearMap.ker t := sub_mem (hKs k x hx) (Submodule.smul_mem _ _ hx)
    have hy1 : y ∘L E.ρ k⁻¹ - c • y ∈ N := sub_mem (hNs k y hy) (Submodule.smul_mem _ _ hy)
    have e : y ∘L E.ρ k⁻¹ - c • y = -(x ∘L E.ρ k⁻¹ - c • x) := by
      rw [neg_sub, sub_eq_sub_iff_add_eq_add, add_comm, h1, add_comm]
    have h0 := hdisj _ (by rw [e]; exact neg_mem hx1) hy1
    exact sub_eq_zero.1 h0
  have hyh : y ∈ hwOf G (wtR μ) := by
    refine ⟨fun a => dual_weight hG μ hyw a, fun a b hab _ => ?_⟩
    refine hdisj _ ?_ (dual_entry_mem hG N hNs a b hy)
    rw [LinearMap.mem_ker, GlobalTheory.T.invariant_intertwines_dual V σ (kF E1 E2) hK E G hG t ht a b y, hty]
    exact hhw.2 a b hab rfl
  have hne : wtDual E μ ≠ ⊥ := by
    intro h
    have h0 : y = 0 := (Submodule.mem_bot ℂ).1 (h ▸ hyw)
    exact hv (by rw [← hty, h0, map_zero])
  exact hv (by rw [← hty]; exact hzero μ (hM μ (t ξ) hv hhw hne) y hyh)
end GlobalTheory.CompanionTheory.RealCountG.InjG
