-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.PhiI.localQuot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T17:30:02.29149+00:00
-- url     : https://prove2.me/submissions/ff5d6cc1-96bf-4baa-9ab0-7e2b7560bca6

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_ad.hex_19.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicFamilySmoothEntriesStatement
import Definitions.hex_4a.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicSublatticeCovolumePositiveStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_cb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocal
import Definitions.hex_cc.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_PhiISemipositive
import Definitions.hex_b9.hex_97.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EigenComponentPolynomialInActionStatement
import Definitions.hex_8c.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicQuotientStructureStatement
import Definitions.hex_14.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicLocalQuotientMapStatement
import Definitions.hex_88.hex_90.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrameStatement
import Definitions.hex_42.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicSpanCoefficientsStatement
import Definitions.hex_53.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsExtendLinearIndependentOfSpanStatement
import Definitions.hex_69.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramDetPosIffLinearIndependentStatement
import Definitions.hex_e3.hex_50.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetCuspFramePlurisubharmonic
import Theorems.hex_e9.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_PhiI_hol_apply
import Theorems.hex_fd.hex_dc.Thm_GlobalTheory_T_holomorphic_local_quotient_map
import Theorems.hex_cb.hex_f9.Thm_GlobalTheory_T_isotropic_quotient_structure
import Theorems.hex_b1.hex_28.Thm_LevelTowerAlt_Sg_MS_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
open ReciprocityTheory.AnForm.A (IsPsh)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
theorem _root_.solution {U : Set (Fin n → ℂ)} {R : (Fin n → ℂ) → RiemLat E g Λ} (hU : IsOpen U) (hHol : IsHolFam U R)
    {t₀ : Fin n → ℂ} (ht₀ : t₀ ∈ U) {I : Submodule (𝓞 E) Λ} (hsat : IsSaturated I) (hiso : IsIsoSub (R t₀).form I) :
    ∃ W : Set (Fin n → ℂ), IsOpen W ∧ t₀ ∈ W ∧ W ⊆ U ∧ ∃ (g' : ℕ) (Λ' : Type) (_ : AddCommGroup Λ') (_ : Module (𝓞 E) Λ')
      (R' : (Fin n → ℂ) → RiemLat E g' Λ') (q : (Fin n → ℂ) → (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)),
      IsHolFam W R' ∧ (∀ x, DifferentiableOn ℂ (fun t => q t x) W) ∧
      (∀ t ∈ W, LinearMap.ker (q t) = Submodule.span ℂ ((R t).P '' I)) ∧
      ∀ t ∈ W, ∀ y z, (∀ u ∈ I, (R t).ip ((R t).P u) y = 0) → (R' t).ip (q t y) (q t z) = (R t).ip y z := by
  obtain ⟨g', k, Λ', i1, i2, e, form', π, hk, hπ, hall⟩ := GlobalTheory.T.isotropic_quotient_structure E g Λ (R t₀) I hsat hiso
  have hform : ∀ t ∈ U, (R t).form = (R t₀).form := fun t ht => hHol.1 t ht t₀ ht₀
  obtain ⟨W, hWo, ht₀W, hWU, q, hq, hqs⟩ := GlobalTheory.T.holomorphic_local_quotient_map g' k g n U (fun i t => (R t).P (e i)) t₀ hU ht₀ hk
    (fun i => hHol.2 (e i)) (hall (R t₀) rfl).1
  have hker : ∀ t ∈ W, LinearMap.ker (q t) = Submodule.span ℂ ((R t).P '' I) := fun t ht => by
    rw [(hqs t ht).2, (hall (R t) (hform t (hWU ht))).2.1]
  have hex : ∀ t ∈ W, ∃ R' : RiemLat E g' Λ', R'.form = form' ∧
      (∀ x, (∀ y ∈ I, (R t).form x y = 0) → R'.P (π x) = q t ((R t).P x)) ∧
      ∀ x y, (∀ v ∈ I, (R t).ip ((R t).P v) x = 0) → R'.ip (q t x) (q t y) = (R t).ip x y := fun t ht =>
    (hall (R t) (hform t (hWU ht))).2.2 (q t) (hqs t ht).1 (hker t ht)
  have hex' : ∀ t, ∃ R' : RiemLat E g' Λ', t ∈ W → (R'.form = form' ∧
      (∀ x, (∀ y ∈ I, (R t).form x y = 0) → R'.P (π x) = q t ((R t).P x)) ∧
      ∀ x y, (∀ v ∈ I, (R t).ip ((R t).P v) x = 0) → R'.ip (q t x) (q t y) = (R t).ip x y) := by
    intro t
    by_cases ht : t ∈ W
    · obtain ⟨R', h⟩ := hex t ht
      exact ⟨R', fun _ => h⟩
    · obtain ⟨R', _⟩ := hex t₀ ht₀W
      exact ⟨R', fun h => absurd h ht⟩
  choose R' hR' using hex'
  refine ⟨W, hWo, ht₀W, hWU, g', Λ', i1, i2, R', q, ⟨fun t ht t' ht' => ?_, fun x' => ?_⟩, hq, hker,
    fun t ht => (hR' t ht).2.2⟩
  · rw [(hR' t ht).1, (hR' t' ht').1]
  · obtain ⟨x, hx, rfl⟩ := hπ x'
    have e1 : Set.EqOn (fun t => (R' t).P (π x)) (fun t => q t ((R t).P x)) W := fun t ht =>
      (hR' t ht).2.1 x (fun y hy => by rw [hform t (hWU ht)]; exact hx y hy)
    exact (hol_apply hq ((hHol.2 x).mono hWU)).congr e1
end GlobalTheory.CompanionTheory.Ar.Cusp.PhiI
