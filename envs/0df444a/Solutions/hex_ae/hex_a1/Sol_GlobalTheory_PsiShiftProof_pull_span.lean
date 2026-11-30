-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.pull_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:01:15.837198+00:00
-- url     : https://prove2.me/submissions/9b1c31bb-56fe-4167-b793-ecd52ba3bee5

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Definitions.hex_be.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPullBasis
import Theorems.hex_38.hex_b2.Thm_GlobalTheory_PhiGam_TwistShift_coe_smul_mem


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
omit [IsScalarTower k k⸨X⸩ V]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {σ : k⸨X⸩ →ₐ[k] k⸨X⸩} (hσ : ∀ a : k⟦X⟧, ∃ b : k⟦X⟧, σ (a : k⸨X⸩) = (b : k⸨X⸩))
    {f : V →ₗ[k] V} (hf : Semi σ f) {n : ℕ} (b c : Fin n → V) (hc : ∀ i, c i = f (b i)) :
    pull f (Submodule.span k⟦X⟧ (Set.range b)) = Submodule.span k⟦X⟧ (Set.range c) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; exact Submodule.subset_span ⟨j, hc j⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy =>
      obtain ⟨e, he⟩ := hσ a
      rw [← algebraMap_smul k⸨X⸩ a y, hf]
      exact (he ▸ TwistShift.coe_smul_mem e hy :)
  · refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨b j, Submodule.subset_span ⟨j, rfl⟩, (hc j).symm⟩
end GlobalTheory.PsiShiftProof
