-- Prove2me | solution 1 for GlobalTheory.CubicalExist.exists_cubicalMetric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:23.645882+00:00
-- url     : https://prove2.me/submissions/1c94c601-6f11-446d-ab7e-31febc225ae8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatStatement
import Definitions.hex_88.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorTrivializationExistsStatement
import Definitions.hex_ca.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlatStatement
import Definitions.hex_e6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricBundleIsomorphismFlatStatement
import Definitions.hex_6d.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricOfFlatMetricStatement
import Definitions.hex_42.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobalStatement
import Definitions.hex_0d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCubicalMetric
import Theorems.hex_a9.hex_18.Thm_GlobalTheory_T_cubical_metric_local_to_global
import Theorems.hex_b2.hex_a3.Thm_GlobalTheory_T_cubical_metric_of_flat_metric
import Theorems.hex_a4.hex_99.Thm_GlobalTheory_T_local_factor_trivialization_exists
import Theorems.hex_5e.hex_a9.Thm_GlobalTheory_T_metric_bundle_isomorphism_flat
import Theorems.hex_fb.hex_2b.Thm_GlobalTheory_T_metric_translation_pullback_flat
import Theorems.hex_cb.hex_92.Thm_GlobalTheory_T_theta_metric_chern_flat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
namespace GlobalTheory.CubicalExist
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), IsFactor B τ (stdLat g) j → (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → IsRigidification B r → InducesPolarisation B τ (stdLat g) j → ∃ h, IsCubicalMetric B τ j r h := by
  intro g E _ _ _ B τ hτ j r hj hsym hr hpol
  apply GlobalTheory.T.cubical_metric_local_to_global hτ j r
  intro b₀ hb₀
  obtain ⟨U, hUo, hbU, hUB, x, φ, hφ⟩ := GlobalTheory.T.local_factor_trivialization_exists hτ j hj hsym hpol b₀ hb₀
  have hτU : IsPeriodMap U τ :=
    ⟨hUo, fun i k => (hτ.2.1 i k).mono hUB, fun b hb => hτ.2.2 b (hUB hb)⟩
  obtain ⟨hθm, hθc⟩ := GlobalTheory.T.theta_metric_chern_flat hτU
  obtain ⟨h1m, h1c⟩ := GlobalTheory.T.metric_translation_pullback_flat hτU (stdLat g) _ _ hθm hθc x
  obtain ⟨h2m, h2c⟩ := GlobalTheory.T.metric_bundle_isomorphism_flat hτU (stdLat g) _ j _ φ h1m h1c hφ
  exact ⟨U, hUo, hbU, hUB, _, GlobalTheory.T.cubical_metric_of_flat_metric hτU j _ r h2m h2c
    ⟨hr.1.mono hUB, fun b hb => hr.2 b (hUB hb)⟩⟩
end GlobalTheory.CubicalExist
