-- Prove2me | solution 1 for GlobalTheory.Published.DiscreteSpectrumGLTwo.exists_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:01:11.109477+00:00
-- url     : https://prove2.me/submissions/daf36e01-6d63-40a2-a5d5-7513c60c457a

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterPrescribedCentre
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0
import Theorems.hex_18.hex_a3.Thm_GlobalTheory_DiscChar_mem_detLine
import Theorems.hex_e5.hex_04.Thm_GlobalTheory_CuspRep_isUnitary_of_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.Published
open GlobalTheory.DiscChar
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.Published
namespace DiscreteSpectrumGLTwo
theorem _root_.solution (H : DiscreteSpectrumGLTwo) {ω : HChar E} (hω : ω.IsUnitary)
    {V : Submodule ℂ (Sm E 2)} (hV : IsDiscreteWith ω V) {φ : Sm E 2} (hφ : φ ∈ V) (hc : ¬ IsCuspidal φ.1) :
    ∃ χ : HChar E, χ ^ 2 = ω ∧ χ.IsUnitary ∧ ∀ ψ ∈ V, ∃ c : ℂ, ∀ g, ψ.1 g = c * (χ.1 (GeneralLinearGroup.det g) : ℂˣ) := by
  obtain ⟨π, -, rfl⟩ | ⟨χ, rfl, rfl⟩ := (H E ω hω V).1 hV
  · exact absurd (π.cusp φ hφ).2 hc
  · exact ⟨χ, rfl, isUnitary_of_pow two_ne_zero hω, fun _ => mem_detLine.1⟩
end DiscreteSpectrumGLTwo
end GlobalTheory.Published
