-- Prove2me | solution 1 for GlobalTheory.T.restrictedProduct_measure_smul_factors_eq_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:57:55.17704+00:00
-- url     : https://prove2.me/submissions/66e5a0bd-3376-458d-8d84-699c7bb6e380

import Mathlib
import Definitions.hex_4a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureSmulFactorsEqSmul
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_db.hex_13.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureSmulFactorsEqSmulStatement
import Theorems.hex_20.hex_95.Thm_GlobalTheory_GaugeEx_ProdScale_isProd_smul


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E], ∀ (d : ℕ) (b : Module.Basis (Fin d) F E) (n M : ℕ) (ν : Measure (Fin n → Fin M → AF F ⊗[F] E)) (mi : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E)) (ri : ℝ≥0) (r : HeightOneSpectrum (𝓞 F) → ℝ≥0), IsProd b ν mi mv → (Function.mulSupport r).Finite → IsProd b ((ri * ∏ᶠ v, r v) • ν) (ri • mi) (fun v => r v • mv v) := by
  first | exact @GlobalTheory.GaugeEx.ProdScale.isProd_smul | exact GlobalTheory.GaugeEx.ProdScale.isProd_smul | (intros; apply GlobalTheory.GaugeEx.ProdScale.isProd_smul <;> assumption)
end _root_.GlobalTheory.T
