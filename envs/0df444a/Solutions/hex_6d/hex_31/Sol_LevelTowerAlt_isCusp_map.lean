-- Prove2me | solution 1 for LevelTowerAlt.isCusp_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:37.701202+00:00
-- url     : https://prove2.me/submissions/72d98010-1308-4fd8-aafe-96127c866a75

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Definitions.hex_1d.hex_c3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeIsometryTransport
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_6a.hex_66.Thm_LevelTowerAlt_imB_P
import Theorems.hex_df.hex_9f.Thm_LevelTowerAlt_imB_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g g' : ℕ} {Λ Λ' : Type} [AddCommGroup Λ]
  [Module (𝓞 E) Λ] [AddCommGroup Λ'] [Module (𝓞 E) Λ'] {Ψ : Type} [Fintype Ψ]
  (R : RiemLat E g Λ) (R' : RiemLat E g' Λ') (φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ))
namespace LevelTowerAlt
theorem _root_.solution (h2 : ∀ x y, R'.ip (φ x) (φ y) = R.ip x y) (α : Λ ≃ₗ[𝓞 E] Λ')
    (hα : ∀ v, R'.P (α v) = φ (R.P v)) (I : Submodule (𝓞 E) Λ) :
    R'.IsCusp (I.map α.toLinearMap) ↔ R.IsCusp I := by
  have h4 : ∀ v w, R'.form (α v) (α w) = R.form v w := fun v w => by
    apply Int.cast_injective (α := ℝ)
    rw [← imB_P, ← imB_P, imB_apply, imB_apply, hα, hα, h2]
  have h5 : ∀ v, α v ∈ I.map α.toLinearMap ↔ v ∈ I := fun v =>
    ⟨fun ⟨w, hw, h⟩ => α.injective h ▸ hw, fun h => Submodule.mem_map_of_mem h⟩
  refine and_congr (by simp) (and_congr ?_ ?_)
  · unfold IsSaturated
    rw [α.surjective.forall]
    simp only [← map_zsmul, h5]
  · unfold IsIsoSub
    rw [α.surjective.forall]
    refine forall_congr' fun v => imp_congr (h5 v) ?_
    rw [α.surjective.forall]
    simp only [h4, h5]
end LevelTowerAlt
