-- Prove2me | solution 1 for LevelTowerAlt.riemann_lattice_isometry_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:03:08.765659+00:00
-- url     : https://prove2.me/submissions/a32af068-ece4-40d1-b20b-fcc749e882ae

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_5c.hex_98.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_FiniteOfTorsion
import Definitions.hex_1d.hex_c3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_RiemannLatticeIsometryTransport
import Theorems.hex_33.hex_44.Thm_LevelTowerAlt_exists_equiv
import Theorems.hex_9e.hex_80.Thm_LevelTowerAlt_nz_map
import Theorems.hex_6d.hex_31.Thm_LevelTowerAlt_isCusp_map
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_8a.hex_d5.Thm_LevelTowerAlt_mem_eig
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
namespace LevelTowerAlt
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (g : ℕ) (Λ : Type) [AddCommGroup Λ] [Module (𝓞 E) Λ] (Ψ : Type) [Fintype Ψ] (R : RiemLat E g Λ) (σ : Ψ → (𝓞 E →+* ℂ)) (g' : ℕ) (Λ' : Type) [AddCommGroup Λ'] [Module (𝓞 E) Λ'] (R' : RiemLat E g' Λ') (φ : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)), IsCMFam σ → φ '' Set.range R.P = Set.range R'.P → (∀ x y, R'.ip (φ x) (φ y) = R.ip x y) → (∀ a x, φ (R.B a x) = R'.B a (φ x)) → R'.cuspW σ = R.cuspW σ ∧ R'.lam1 = R.lam1 ∧ (∀ m, R'.HasRank σ m ↔ R.HasRank σ m) ∧ ∃ α : Λ ≃ₗ[𝓞 E] Λ', (∀ v, R'.P (α v) = φ (R.P v)) ∧ ∀ I, IsIsoSub R.form I → R'.nz σ (I.map α.toLinearMap) = R.nz σ I := by
  intro E _ _ _ g Λ _ _ Ψ _ R σ g' Λ' _ _ R' φ hσ h1 h2 h3
  obtain ⟨α, hα⟩ := exists_equiv R R' φ h1 h3
  refine ⟨?_, ?_, fun m => forall_congr' fun τ => ?_, α, hα, fun I _ => nz_map R R' φ hσ h2 h3 α hα I⟩
  · unfold RiemLat.cuspW
    congr 2
    ext x
    constructor
    · rintro ⟨I', hI, rfl⟩
      obtain ⟨I, rfl⟩ : ∃ I : Submodule (𝓞 E) Λ, I.map α.toLinearMap = I' :=
        ⟨I'.comap α.toLinearMap, Submodule.map_comap_eq_of_surjective α.surjective I'⟩
      exact ⟨I, (isCusp_map R R' φ h2 α hα I).1 hI, by rw [nz_map R R' φ hσ h2 h3 α hα]⟩
    · rintro ⟨I, hI, rfl⟩
      exact ⟨_, (isCusp_map R R' φ h2 α hα I).2 hI, by rw [nz_map R R' φ hσ h2 h3 α hα]⟩
  · unfold RiemLat.lam1 RiemLat.normSq
    congr 1
    ext x
    simp only [Set.mem_setOf_eq]
    rw [α.surjective.exists]
    simp only [hα, h2, ne_eq, α.map_eq_zero_iff]
  · have h4 : eigSp R'.B (σ τ) = (eigSp R.B (σ τ)).map φ.toLinearMap := by
      ext y
      obtain ⟨x, rfl⟩ := φ.surjective y
      rw [Submodule.mem_map_equiv, φ.symm_apply_apply, mem_eig, mem_eig]
      simp only [← h3, ← map_smul, φ.injective.eq_iff]
    rw [h4, LinearEquiv.finrank_map_eq]
end LevelTowerAlt
