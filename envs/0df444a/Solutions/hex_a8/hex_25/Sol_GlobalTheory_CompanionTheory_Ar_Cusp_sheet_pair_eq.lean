-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.sheet_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:14:12.280615+00:00
-- url     : https://prove2.me/submissions/0ca3e8b8-e170-45f7-802d-2d46a3775602

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_0e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeL
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticOnNhdOfDifferentiableOn
import Definitions.hex_03.hex_45.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariables
import Definitions.hex_50.hex_21.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SheetCoverOfArithmeticVariety
import Theorems.hex_46.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_sheetNorm_eq_torusSat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Cusp
theorem _root_.solution {P : Ideal (MRing J)} {Bd : Set ((Σ k, J k) → ℂ)} {nc : ℕ}
    {χ : Fin nc → GroundTheory.Heights₂.Heights.LowerBoundFree.SncChart P n Bd} {V B : ℕ → Set (Fin n → ℂ)}
    {γ : ℕ → (Fin n → ℂ) → (Σ k, J k) → ℂ} (hS : IsSheetCover χ V B γ)
    (Ψ : (((k : K) → J k) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) {m m' : ℕ} {t t' : Fin n → ℂ}
    (ht : t ∈ B m) (ht' : t' ∈ B m') (h0 : Ψ (segre (γ m t)) 0 ≠ 0) (h0' : Ψ (segre (γ m' t')) 0 ≠ 0)
    (h : sheetNorm Ψ (γ m t) = sheetNorm Ψ (γ m' t')) : m = m' ∧ t = t' := by
  have htV := (hS.meas m).2 ht
  have htV' := (hS.meas m').2 ht'
  have hT := sheetNorm_eq_torusSat Ψ (hS.mem m' t' htV').1.1 h0 h0' h
  by_cases hm : m = m'
  · subst hm
    exact ⟨rfl, hS.inj m t htV t' htV' hT⟩
  · exfalso
    obtain ⟨_, rfl, c, hc, hw⟩ := hT
    exact hS.disj m m' hm t ht ⟨γ m' t', ⟨t', ht', rfl⟩, c, hc, hw⟩
end GlobalTheory.CompanionTheory.Ar.Cusp
