-- Prove2me | solution 1 for GlobalTheory.TowU.FourWeyl.adelicHaar_piSigma_eq_const_mul_selfDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:53:22.062496+00:00
-- url     : https://prove2.me/submissions/a6d5a1e2-14a6-48f7-9cc1-df1a06430039

import Mathlib
import Definitions.hex_8c.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DblActId
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzLeviInverseTranspose
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_e9.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicFourierRealisesWeylElement
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_cf.hex_93.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_adele
import Theorems.hex_67.hex_7f.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_adele
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.TowU
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.TowU GlobalTheory.TowU.FourWeyl
open GlobalTheory.AdelicSvN.Weyl GlobalTheory.AdelicSvNLevi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.TowU.FourWeyl
theorem _root_.solution (m : MeasurableSpace (κ → AdeleRing (𝓞 F) F))
    (hm : m = @MeasurableSpace.pi κ _ fun _ => measurableSpace_adeleRing F)
    (μ : @Measure (κ → AdeleRing (𝓞 F) F) m) (hμ : @Measure.IsAddHaarMeasure _ _ _ m μ) :
    ∃ k : ℝ≥0, k ≠ 0 ∧ (∀ f : (κ → AdeleRing (𝓞 F) F) → ℂ, ∫ x, f x ∂μ = (k : ℂ) * ∫ x, f x ∂(adeleMeasurePi F)) ∧
      ∀ g : (κ → AdeleRing (𝓞 F) F) → ℝ≥0∞, ∫⁻ x, g x ∂μ = k * ∫⁻ x, g x ∂(adeleMeasurePi F) := by
  subst hm
  letI : MeasurableSpace (AdeleRing (𝓞 F) F) := measurableSpace_adeleRing F
  haveI : BorelSpace (AdeleRing (𝓞 F) F) := borelSpace_adeleRing F
  haveI := GlobalTheory.AdelicUnitaryTop.locallyCompact_adele F
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_adele F
  haveI : BorelSpace (κ → AdeleRing (𝓞 F) F) := Pi.borelSpace
  have h := Measure.isAddLeftInvariant_eq_smul μ (adeleMeasurePi F (ι := κ))
  generalize Measure.addHaarScalarFactor μ (adeleMeasurePi F (ι := κ)) = k at h
  refine ⟨k, fun h0 => ?_, fun f => ?_, fun g => ?_⟩
  · rw [h0, zero_smul] at h
    exact hμ.toIsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty (by rw [h]; rfl)
  · rw [h, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  · rw [h, lintegral_smul_measure]
    rfl
end GlobalTheory.TowU.FourWeyl
