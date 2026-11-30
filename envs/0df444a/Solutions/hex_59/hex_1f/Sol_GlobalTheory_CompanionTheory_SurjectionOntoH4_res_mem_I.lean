-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.res_mem_I
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:31:46.164654+00:00
-- url     : https://prove2.me/submissions/7c054306-cd6a-47e0-8cda-b7abc3221fc2

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_92.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CombinatorialCechAcyclic
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
variable {K : Type} [Field K] {A : Type} [CommRing A] [Algebra K A] {n d : ℕ} (C : ChartRings K A n d)
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4
theorem _root_.solution {S T : Finset (Fin d)} (h : S ⊆ T) (x : C.R S) (hx : x ∈ C.I S) : C.res h x ∈ C.I T := by
  have hle : C.I S ≤ (C.I T).comap (C.res h) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change C.res h _ ∈ C.I T
    rw [C.res_comp]
    by_cases hT : T = ∅
    · exact Ideal.subset_span ⟨k, Or.inl hT, rfl⟩
    by_cases hkT : k ∈ T
    · exact Ideal.subset_span ⟨k, Or.inr hkT, rfl⟩
    · obtain ⟨k', hk'⟩ := Finset.nonempty_iff_ne_empty.2 hT
      rw [C.t_eq T k' hk' k]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k', Or.inr hk', rfl⟩)
  exact hle hx
end GlobalTheory.CompanionTheory.SurjectionOntoH4
