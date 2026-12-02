-- Prove2me | solution 1 for GlobalTheory.GaugeEx.GramDensity.lintegral_tup_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:31:59.465834+00:00
-- url     : https://prove2.me/submissions/6233e660-74f0-45f4-96e8-cae037bb9896

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_94.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LrActScalar
import Definitions.hex_34.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetConsColNeZero
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HformMulVecRight
import Definitions.hex_4b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreFamilyHermitianQuadraticFormAtUnitProps
import Definitions.hex_88.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibreMeasureInvariantSupportedOrbitNeZeroStatement
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompacts
import Definitions.hex_7e.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousDistribHaarCharUnits
import Definitions.hex_08.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorNiceRingArtinianReducedOpenUnits
import Definitions.hex_4a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramMapPairsContinuousDensityNearDiagonal
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.GramDensity
namespace GlobalTheory.GaugeEx.GramDensity
theorem _root_.solution {S : Type} [MeasurableSpace S] (lam : Measure S) [SigmaFinite lam] (M : ℕ)
    (f : (Fin 2 → Fin M → S) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ X, f X ∂(tupMeas lam 2 M) =
      ∫⁻ y, ∫⁻ z, f ![y 0, z] ∂(Measure.pi fun _ => lam) ∂(tupMeas lam 1 M) := by
  have h2 := (measurePreserving_finTwoArrow (Measure.pi fun _ : Fin M => lam)).symm
  have h1 := measurePreserving_funUnique (Measure.pi fun _ : Fin M => lam) (Fin 1)
  unfold tupMeas
  rw [← h2.lintegral_comp hf, lintegral_prod (fun a => f (MeasurableEquiv.finTwoArrow.symm a))
      (hf.comp h2.measurable).aemeasurable,
    ← h1.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
  rfl
end GlobalTheory.GaugeEx.GramDensity
