-- Prove2me | solution 1 for GlobalTheory.Published.DiscreteSpectrumGLTwo.sSup_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:08:22.000356+00:00
-- url     : https://prove2.me/submissions/7a7bc353-cc54-4479-ac18-e31535f6b25a

import Mathlib
import Definitions.hex_57.hex_1e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsNormalisedOfIsDiscrete_4716b443fa233e01
import Definitions.hex_aa.hex_fb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsDiscreteOfIsNormalised_4239c47e35479b35
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_c5.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterPrescribedCentre
import Definitions.hex_12.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteSpectrumGLTwoOfCuspidalSpectrum_fe97da3f31f7b8b0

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
theorem _root_.solution (H : DiscreteSpectrumGLTwo) {ω : HChar E} (hω : ω.IsUnitary) :
    sSup {V : Submodule ℂ (Sm E 2) | IsDiscreteWith ω V} =
      (⨆ (π : CuspSub E 2) (_ : π.HasCentral ω), π.V) ⊔ ⨆ (χ : HChar E) (_ : χ ^ 2 = ω), detLine 2 χ := by
  refine le_antisymm (sSup_le fun V hV => ?_) (sup_le (iSup₂_le fun π h => le_sSup ((H E ω hω _).2 (.inl ⟨π, h, rfl⟩)))
    (iSup₂_le fun χ h => le_sSup ((H E ω hω _).2 (.inr ⟨χ, h, rfl⟩))))
  obtain ⟨π, h, rfl⟩ | ⟨χ, h, rfl⟩ := (H E ω hω V).1 hV
  · exact le_sup_of_le_left (le_iSup₂_of_le π h le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le χ h le_rfl)
end DiscreteSpectrumGLTwo
end GlobalTheory.Published
