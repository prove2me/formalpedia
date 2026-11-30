-- Prove2me | solution 1 for PositivityTheory.Xgn.KernelLatticeBaseChange.exists_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:34:30.128978+00:00
-- url     : https://prove2.me/submissions/25f3a37d-6294-40d0-a5d5-5d72f464ebdd

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Theorems.hex_43.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_exists_dualBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.KernelLatticeBaseChange
namespace PositivityTheory.Xgn.KernelLatticeBaseChange
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
    {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]
    (Δ : AddSubgroup (V × Z)) (M : AddSubgroup V) (U : Submodule Ω V) (N : ℕ)
    (hΔ : ∀ a ∈ R, ∀ v ∈ Δ, a • v ∈ Δ) (hM : LocFree R N M) (hU : Summand M U)
    (hs : ∀ g ∈ M, g ∈ U → ∃ m, (g, m) ∈ Δ) :
    ∃ σ : V →ₗ[Ω] Z, ∀ v ∈ M, v ∈ U → (v, σ v) ∈ Δ := by
  let L : Submodule R V := { M with smul_mem' := fun a e he => hM.1 a a.2 e he }
  obtain ⟨k, φ, v, hφ, hv⟩ := LocFreeProj.exists_dualBasis (L := L) (r := N) hM
  obtain ⟨ρ, h1, h2, h3⟩ := hU
  have hz : ∀ i, ∃ z : Z, (ρ (v i : V), z) ∈ Δ := fun i => hs _ (h3 _ (v i).2) (h1 _)
  choose z hz using hz
  refine ⟨∑ i, (φ i).smulRight (z i), fun e he heU => ?_⟩
  have h4 := congrArg ρ (hv e)
  rw [h2 e heU, map_sum] at h4
  simp only [map_smul] at h4
  have : (e, (∑ i, (φ i).smulRight (z i)) e) = ∑ i, φ i e • (ρ (v i : V), z i) := by
    ext
    · simp [Prod.fst_sum, h4]
    · simp [Prod.snd_sum]
  rw [this]
  exact AddSubgroup.sum_mem _ fun i _ => hΔ _ (hφ i e he) _ (hz i)
end PositivityTheory.Xgn.KernelLatticeBaseChange
