-- Prove2me | solution 1 for GlobalTheory.span_inf_eq_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:45.560801+00:00
-- url     : https://prove2.me/submissions/6ac067b9-1963-4716-9035-480ceed04120

import Mathlib
import Definitions.hex_d0.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreMore
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeSpanIntersectionSubspace
import Theorems.hex_46.hex_90.Thm_GlobalTheory_exists_ringOfIntegers_smul_mem_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (K : Type) [Field K] [NumberField K] (r : ℕ)
    (E : Submodule (𝓞 K) (Fin r → K)) (V : Submodule K (Fin r → K))
    (hE : Submodule.span K (E : Set (Fin r → K)) = ⊤) :
    Submodule.span K ((E ⊓ V.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin r → K)) :
      Set (Fin r → K)) = V := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    exact (Submodule.mem_inf.mp hx).2
  · intro v hv
    have hv' : v ∈ Submodule.span K (E : Set (Fin r → K)) := by rw [hE]; trivial
    obtain ⟨d, hd, hdv⟩ := exists_ringOfIntegers_smul_mem_of_mem_span E hv'
    have hdK : (algebraMap (𝓞 K) K d) ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)]
    have hmem : d • v ∈ (E ⊓ V.restrictScalars (𝓞 K) : Submodule (𝓞 K) (Fin r → K)) := by
      refine Submodule.mem_inf.mpr ⟨hdv, ?_⟩
      show d • v ∈ V
      rw [← algebraMap_smul K d]
      exact V.smul_mem _ hv
    have key : v = (algebraMap (𝓞 K) K d)⁻¹ • (d • v) := by
      rw [← algebraMap_smul K d, smul_smul, inv_mul_cancel₀ hdK, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hmem)
end GlobalTheory
