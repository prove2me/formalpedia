-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NilUnimod.rightInvariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:16:54.388933+00:00
-- url     : https://prove2.me/submissions/b06468d5-22f2-4797-bcf5-cd70b64b8e79

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_b9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemNilSet
import Theorems.hex_28.hex_00.Thm_GlobalTheory_CompanionTheory_NilUnimod_map_mul_right
import Theorems.hex_95.hex_05.Thm_GlobalTheory_CompanionTheory_NilUnimod_modular_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilUnimod
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
namespace GlobalTheory.CompanionTheory.NilUnimod
theorem _root_.solution
    (hc : ∀ (u : H), ∀ C ∈ 𝓝 (1 : H), ∃ φ : H ≃* H, Continuous φ ∧ Continuous φ.symm ∧ φ u ∈ C)
    (ν : Measure H) [ν.IsHaarMeasure] : ν.IsMulRightInvariant :=
  ⟨fun g => by rw [map_mul_right ν g, modular_eq_one hc g, one_smul]⟩
end GlobalTheory.CompanionTheory.NilUnimod
