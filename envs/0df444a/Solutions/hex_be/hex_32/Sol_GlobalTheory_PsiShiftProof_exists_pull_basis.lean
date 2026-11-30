-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.exists_pull_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:53:20.489155+00:00
-- url     : https://prove2.me/submissions/37230894-dfea-4f08-b09a-4c7976926565

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module k⸨X⸩ V] [Module k⟦X⟧ V] [Module k V]
  [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V]
omit [Module k⟦X⟧ V] [IsScalarTower k⟦X⟧ k⸨X⸩ V] [IsScalarTower k k⸨X⸩ V]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {σ : k⸨X⸩ →ₐ[k] k⸨X⸩} {f : V →ₗ[k] V} (hf : Semi σ f)
    (ht : Submodule.span k⸨X⸩ (Set.range f) = ⊤) {n : ℕ} (b : Module.Basis (Fin n) k⸨X⸩ V) :
    ∃ c : Module.Basis (Fin n) k⸨X⸩ V, ∀ i, c i = f (b i) := by
  have h : ⊤ ≤ Submodule.span k⸨X⸩ (Set.range fun j => f (b j)) := by
    rw [← ht]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [hf]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨Module.Basis.mk (linearIndependent_of_top_le_span_of_card_eq_finrank h
    (Module.finrank_eq_card_basis b).symm) h, fun i => Module.Basis.mk_apply _ _ i⟩
end GlobalTheory.PsiShiftProof
