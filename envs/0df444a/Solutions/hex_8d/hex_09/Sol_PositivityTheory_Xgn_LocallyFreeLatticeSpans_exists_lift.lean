-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:46:39.92401+00:00
-- url     : https://prove2.me/submissions/b578db0e-697a-4c64-873e-7ba933f69094

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω)
  {V Z : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup Z] [Module Ω Z]
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution {E : Type} [AddCommGroup E] [Module Ω E] (Δ : AddSubgroup E)
    (hΔ : ∀ a ∈ R, ∀ v ∈ Δ, a • v ∈ Δ) (q : E →ₗ[Ω] V) (π : V →ₗ[Ω] V) {N : ℕ}
    (L : AddSubgroup V) (hL : LocFree R N L) (h : ∀ v ∈ L, ∃ e ∈ Δ, q e = π v) :
    ∃ σ : V →ₗ[Ω] E, (∀ v, q (σ v) = π v) ∧ ∀ v ∈ L, σ v ∈ Δ := by
  let L' : Submodule R V := { L with smul_mem' := fun a e he => hL.1 a a.2 e he }
  obtain ⟨k, φ, v, hφ, hv⟩ := LocFreeProj.exists_dualBasis (L := L') (r := N) hL
  have hz : ∀ i, ∃ e ∈ Δ, q e = π (v i) := fun i => h _ (v i).2
  choose z hz hz' using hz
  refine ⟨∑ i, (φ i).smulRight (z i), fun x => ?_, fun x hx => ?_⟩
  · conv_rhs => rw [← hv x]
    simp [map_sum, hz']
  · simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact AddSubgroup.sum_mem _ fun i _ => hΔ _ (hφ i x hx) _ (hz i)
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
