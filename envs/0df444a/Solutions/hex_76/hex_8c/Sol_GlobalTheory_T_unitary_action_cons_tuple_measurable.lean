-- Prove2me | solution 1 for GlobalTheory.T.unitary_action_cons_tuple_measurable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T04:33:29.612565+00:00
-- url     : https://prove2.me/submissions/fdb7ea18-63c1-4ce2-b22d-42733f9dde9e

import Mathlib
import Definitions.hex_b7.hex_23.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryActionConsTupleMeasurable
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_58.hex_e2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitaryActionConsTupleMeasurableStatement
import Theorems.hex_b6.hex_e9.Thm_GlobalTheory_CompanionTheory_SW_Fact_measurable_actW_consTup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R], IsLocR R → ∀ (n M : ℕ) (J : Matrix (Fin (M + 1)) (Fin (M + 1)) E) (g : HA R σ J), Measurable (fun X : Fin n → Fin M → R ⊗[F] E => actW R σ J g (consTup X)) := by
  first | exact @GlobalTheory.CompanionTheory.SW.Fact.measurable_actW_consTup | exact GlobalTheory.CompanionTheory.SW.Fact.measurable_actW_consTup | (intros; apply GlobalTheory.CompanionTheory.SW.Fact.measurable_actW_consTup <;> assumption)
end _root_.GlobalTheory.T
