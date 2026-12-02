-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FourierComplete.compactSpace_quotient
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:51:15.101766+00:00
-- url     : https://prove2.me/submissions/39788b06-f58b-4705-97c0-d611c7d5ce40

import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_be.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicCharacterOrthogonalIsRationalStatement
import Definitions.hex_dd.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqZeroOfFourierCoefficientsVanish
import Definitions.hex_b3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsCovolOne
import Definitions.hex_f0.hex_70.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_AdlEqZeroOfMemNbhd
import Definitions.hex_b8.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NumFieldHosCountable
import Definitions.hex_00.hex_ed.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_FdSetIntegralCharEqZero
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierComplete
open scoped Pointwise
variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
theorem _root_.solution (Λ : AddSubgroup V) {K : Set V} (hK : IsCompact K)
    (hc : ∀ x, ∃ l ∈ Λ, x - l ∈ K) : CompactSpace (V ⧸ Λ)  := by
  refine ⟨?_⟩
  have h : (Set.univ : Set (V ⧸ Λ)) = QuotientAddGroup.mk '' K := by
    ext x
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    simp only [Set.mem_univ, true_iff]
    obtain ⟨l, hl, hk⟩ := hc y
    refine ⟨y - l, hk, ?_⟩
    exact (QuotientAddGroup.eq.2 (by simpa using Λ.neg_mem hl))
  rw [h]
  exact hK.image continuous_quot_mk

