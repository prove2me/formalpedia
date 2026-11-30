-- Prove2me | solution 1 for LevelTowerAlt.nz_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:42.59665+00:00
-- url     : https://prove2.me/submissions/d6ffd71e-3ac0-49df-86dc-51fa4e25788b

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Definitions.hex_1d.hex_c3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeIsometryTransport
import Theorems.hex_92.hex_61.Thm_LevelTowerAlt_proj_equiv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_db.hex_28.Thm_LevelTowerAlt_eigComp_eq
import Theorems.hex_aa.hex_19.Thm_LevelTowerAlt_exists_family
import Theorems.hex_79.hex_60.Thm_LevelTowerAlt_nz_eq
import Theorems.hex_74.hex_07.Thm_LevelTowerAlt_relIndex_map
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
theorem _root_.solution {σ : Ψ → (𝓞 E →+* ℂ)} (hσ : IsCMFam σ) (h2 : ∀ x y, R'.ip (φ x) (φ y) = R.ip x y)
    (h3 : ∀ a x, φ (R.B a x) = R'.B a (φ x)) (α : Λ ≃ₗ[𝓞 E] Λ') (hα : ∀ v, R'.P (α v) = φ (R.P v))
    (I : Submodule (𝓞 E) Λ) : R'.nz σ (I.map α.toLinearMap) = R.nz σ I := by
  by_cases hI : I = ⊥
  · subst hI
    rw [Submodule.map_bot, RiemLat.nz, RiemLat.nz, dif_neg, dif_neg]
    · rintro ⟨r, v, h1, h4, h5, -⟩
      exact h5.ne_zero ⟨0, h1⟩ (h4 _)
    · rintro ⟨r, v, h1, h4, h5, -⟩
      exact h5.ne_zero ⟨0, h1⟩ (h4 _)
  have := R.free
  have := R.fin
  obtain ⟨r, v, hv⟩ := exists_family hI
  have h4 : (Submodule.span (𝓞 E) (Set.range fun a => α (v a))).toAddSubgroup.relIndex
      (I.map α.toLinearMap).toAddSubgroup =
      (Submodule.span (𝓞 E) (Set.range v)).toAddSubgroup.relIndex I.toAddSubgroup := by
    rw [← relIndex_map α.toLinearMap α.injective, Submodule.map_span, ← Set.range_comp]
    rfl
  have hw : IsNzFamily (I.map α.toLinearMap) r fun a => α (v a) :=
    ⟨hv.1, fun a => Submodule.mem_map_of_mem (hv.2.1 a), hv.2.2.1.map' α.toLinearMap α.ker, h4 ▸ hv.2.2.2⟩
  rw [nz_eq R hσ hv, nz_eq R' hσ hw, RiemLat.nzOf, RiemLat.nzOf, h4]
  simp only [RiemLat.gram, eigComp_eq, hα, proj_equiv R R' φ h3, h2]
end LevelTowerAlt
