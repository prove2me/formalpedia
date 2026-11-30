-- Prove2me | solution 1 for GlobalTheory.T.integralPointsFinitePlaceTensor_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:46:12.199871+00:00
-- url     : https://prove2.me/submissions/ef9a5897-65bc-468c-acae-277291a1b3e0

import Mathlib
import Definitions.hex_ca.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorProperties
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Theorems.hex_40.hex_f1.Thm_GlobalTheory_GaugeEx_IntBasis_main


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), (∀ v : HeightOneSpectrum (𝓞 F), IsCompact (intV b v) ∧ IsOpen (intV b v)) ∧ (∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, (1 : Fv F v ⊗[F] E) ∈ intV b v ∧ (∀ y ∈ intV b v, ∀ z ∈ intV b v, y * z ∈ intV b v) ∧ ∀ y ∈ intV b v, sigR (Fv F v) σ y ∈ intV b v) ∧ (∀ z : AF F ⊗[F] E, ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, prV v z ∈ intV b v) ∧ ∀ (d' : ℕ) (b' : Module.Basis (Fin d') F E), ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, intV b v = intV b' v := by
  first | exact @GlobalTheory.GaugeEx.IntBasis.main | exact GlobalTheory.GaugeEx.IntBasis.main | (intros; apply GlobalTheory.GaugeEx.IntBasis.main <;> assumption)
end _root_.GlobalTheory.T
