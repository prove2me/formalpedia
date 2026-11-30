-- Prove2me | solution 1 for GlobalTheory.DetGen.exists_family_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:36:33.316633+00:00
-- url     : https://prove2.me/submissions/f5f83132-f241-40a9-9954-1996263fe838

import Mathlib
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthCommensurableSpanSpanOfDetNeZero
import Definitions.hex_77.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeterminantLemmaDiscreteValuationRingQuotientLen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass GlobalTheory.Cut
open IsDiscreteValuationRing
open GlobalTheory GlobalTheory.DetGen
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace GlobalTheory.DetGen
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (N : Submodule O (ι → O)) :
    ∃ r : ι → ι → O, (∀ p, r p ∈ N) ∧ ∀ P : Submodule O (ι → O), (∀ p, r p ∈ P) → N ≤ P := by
  classical
  obtain ⟨n, snf⟩ := N.smithNormalForm (Pi.basisFun O ι)
  refine ⟨Function.extend snf.f (fun i => (snf.bN i : ι → O)) 0, fun p => ?_, fun P hP => ?_⟩
  · by_cases h : ∃ i, snf.f i = p
    · obtain ⟨i, rfl⟩ := h
      rw [snf.f.injective.extend_apply]
      exact (snf.bN i).2
    · rw [Function.extend_apply' _ _ _ h]
      exact N.zero_mem
  · intro v hv
    have h1 : (⟨v, hv⟩ : N) ∈ P.comap N.subtype := by
      have : Submodule.span O (Set.range snf.bN) ≤ P.comap N.subtype := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        have := hP (snf.f i)
        rw [snf.f.injective.extend_apply] at this
        exact this
      exact this (by rw [snf.bN.span_eq]; trivial)
    exact h1
end GlobalTheory.DetGen
