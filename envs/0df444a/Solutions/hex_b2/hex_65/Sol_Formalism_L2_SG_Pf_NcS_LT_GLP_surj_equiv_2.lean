-- Prove2me | solution 2 for Formalism.L2.SG.Pf.NcS.LT.GLP.surj_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:32:07.469345+00:00
-- url     : https://prove2.me/submissions/67f00890-83b8-4412-9c94-c032e9c84e20

import Mathlib
import Definitions.hex_94.hex_1c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSGLP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.LT Formalism.L2.SG.Pf.NcS.LT.GLP
variable {K : Type*} [Field K]
namespace Formalism.L2.SG.Pf.NcS.LT.GLP
theorem _root_.solution {C W : Type*} [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup W] [Module K W] (L1 L2 : C →ₗ[K] W) (h1 : Function.Surjective L1)
    (h2 : Function.Surjective L2) : ∃ δ : C ≃ₗ[K] C, ∀ c, L1 (δ c) = L2 c := by
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective L1 (LinearMap.range_eq_top.mpr h1)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker L2).subtype
    (LinearMap.ker L2).ker_subtype
  have hdim : Module.finrank K (LinearMap.ker L2) = Module.finrank K (LinearMap.ker L1) := by
    have e1 := LinearMap.finrank_range_add_finrank_ker L1
    have e2 := LinearMap.finrank_range_add_finrank_ker L2
    rw [LinearMap.range_eq_top.mpr h1, finrank_top] at e1
    rw [LinearMap.range_eq_top.mpr h2, finrank_top] at e2
    omega
  let e : LinearMap.ker L2 ≃ₗ[K] LinearMap.ker L1 := by
    first
    | exact LinearEquiv.ofFinrankEq _ _ hdim
    | exact LinearEquiv.ofFinrankEq hdim
  let δ : C →ₗ[K] C := s ∘ₗ L2 + (LinearMap.ker L1).subtype ∘ₗ (e.toLinearMap ∘ₗ p)
  have hδ : ∀ c, δ c = s (L2 c) + ((e (p c) : LinearMap.ker L1) : C) := by
    intro c
    first
    | rfl
    | simp [δ]
  have hL1 : ∀ c, L1 (δ c) = L2 c := by
    intro c
    have h1' : L1 (s (L2 c)) = L2 c := by simpa using LinearMap.congr_fun hs (L2 c)
    have h2' : L1 ((e (p c) : LinearMap.ker L1) : C) = 0 := LinearMap.mem_ker.mp (e (p c)).2
    rw [hδ, map_add, h1', h2', add_zero]
  have hinj : Function.Injective δ := by
    refine (injective_iff_map_eq_zero δ).mpr fun c hc => ?_
    have hc2 : L2 c = 0 := by rw [← hL1 c, hc, map_zero]
    have hpc : p c = ⟨c, hc2⟩ := by simpa using LinearMap.congr_fun hp ⟨c, hc2⟩
    rw [hδ, hc2, map_zero, zero_add, hpc] at hc
    have hk : (⟨c, hc2⟩ : LinearMap.ker L2) = 0 := by simpa using hc
    first
    | exact congrArg Subtype.val hk
    | simpa using congrArg Subtype.val hk
  refine ⟨LinearEquiv.ofInjectiveEndo δ hinj, fun c => ?_⟩
  first
  | exact hL1 c
  | simpa using hL1 c
end Formalism.L2.SG.Pf.NcS.LT.GLP
