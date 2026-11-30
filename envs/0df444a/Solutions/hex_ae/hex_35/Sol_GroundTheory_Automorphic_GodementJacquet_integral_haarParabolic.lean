-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.integral_haarParabolic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:09:51.448486+00:00
-- url     : https://prove2.me/submissions/4cc2e034-6524-4121-addf-76f134724672

import Mathlib
import Definitions.hex_89.hex_79.Def_GroundTheory_AutomorphicForms_GL2_GJZetaDefs
import Definitions.hex_92.hex_2e.Def_GroundTheory_AutomorphicForms_Measures
import Definitions.hex_35.hex_e9.Def_GroundTheory_AutomorphicForms_GL2_GJParabolicFubini
import Theorems.hex_30.hex_9a.Thm_GroundTheory_Automorphic_GodementJacquet_continuous_leviRatio
import Theorems.hex_fe.hex_38.Thm_GroundTheory_Automorphic_GodementJacquet_haarParabolic_eq_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory Measure Topology Set
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α]
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace (GL (Fin n) F)]
  [BorelSpace (GL (Fin n) F)]
variable {β : Fin n → α}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (μ𝔪 : Measure (LeviIndex n β → F))
    (μ𝔫 : Measure (UnipotentIndex n β → F)) [μ𝔪.IsAddHaarMeasure] [μ𝔫.IsAddHaarMeasure]
    {H : blockUpper F n β → ℂ} (hH : Integrable H (haarParabolic (parabolicMeasure β μ𝔪 μ𝔫))) :
    ∫ p, H p ∂(haarParabolic (parabolicMeasure β μ𝔪 μ𝔫)) =
      ∫ m, (leviRatio β m : ℂ) * ∫ u, H (parabolicMk β m u) ∂μ𝔫 ∂(haarLevi β μ𝔪) := by
  have hθ : Measurable fun m : levi F n β => leviRatio β m :=
    continuous_leviRatio.measurable
  rw [haarParabolic_eq_map] at hH ⊢
  have hΘ := (parabolicMkHomeomorph (F := F) β).measurableEmbedding
  rw [hΘ.integral_map]
  calc ∫ z, H (parabolicMkHomeomorph β z)
        ∂((haarLevi β μ𝔪).withDensity fun m => (leviRatio β m : ℝ≥0∞)).prod μ𝔫
      = ∫ m, ∫ u, H (parabolicMkHomeomorph β (m, u)) ∂μ𝔫
          ∂((haarLevi β μ𝔪).withDensity fun m => (leviRatio β m : ℝ≥0∞)) :=
        integral_prod _ ((hΘ.integrable_map_iff).1 hH)
    _ = ∫ m, leviRatio β m • ∫ u, H (parabolicMkHomeomorph β (m, u)) ∂μ𝔫 ∂(haarLevi β μ𝔪) :=
        integral_withDensity_eq_integral_smul hθ _
    _ = _ := by
        congr 1
end GroundTheory.Automorphic.GodementJacquet
