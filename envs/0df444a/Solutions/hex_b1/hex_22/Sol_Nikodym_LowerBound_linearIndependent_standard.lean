-- Prove2me | solution 1 for Nikodym.LowerBound.linearIndependent_standard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:10:26.925628+00:00
-- url     : https://prove2.me/submissions/7561eb2c-a2f9-4ed4-9f7b-1654be19e678

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_f7.hex_16.Def_Nikodym_LowerBound_Hilbert_Shadow
import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Theorems.hex_21.hex_73.Thm_Nikodym_LowerBound_eq_zero_of_support_subset_standard

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial MonomialOrder Finset
open scoped MonomialOrder
variable {K : Type*} [Field K] {d : ℕ}
variable {I : Ideal (MvPolynomial (Fin d) K)}
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    LinearIndependent K
      (fun α : standardExponents I ↦ Ideal.Quotient.mk I (monomial (α : Fin d →₀ ℕ) (1 : K))) := by
  have hmon : LinearIndependent K (fun α : standardExponents I ↦
      (monomial (α : Fin d →₀ ℕ) (1 : K) : MvPolynomial (Fin d) K)) := by
    have := (basisMonomials (Fin d) K).linearIndependent.comp
      (fun α : standardExponents I ↦ (α : Fin d →₀ ℕ)) Subtype.val_injective
    simpa [Function.comp_def, coe_basisMonomials] using this
  have key := hmon.map (f := (Ideal.Quotient.mkₐ K I).toLinearMap) ?_
  · simpa [Function.comp_def, Ideal.Quotient.mkₐ_eq_mk] using key
  · rw [Submodule.disjoint_def]
    intro g hg hgker
    have hsupp : ↑g.support ⊆ standardExponents I := by
      have hspan : Submodule.span K
          (Set.range fun α : standardExponents I ↦
            (monomial (α : Fin d →₀ ℕ) (1 : K) : MvPolynomial (Fin d) K)) ≤
          restrictSupport K (standardExponents I) := by
        rw [restrictSupport_eq_span]
        exact Submodule.span_mono (Set.range_subset_iff.mpr fun α ↦ ⟨α, α.2, rfl⟩)
      exact (mem_restrictSupport_iff K).mp (hspan hg)
    have hgI : g ∈ I := by
      rw [LinearMap.mem_ker, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem] at hgker
      exact hgker
    exact eq_zero_of_support_subset_standard hsupp hgI
end Nikodym.LowerBound
