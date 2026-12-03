-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.Build.evC_bdry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:34:37.300016+00:00
-- url     : https://prove2.me/submissions/8f60403f-0583-415e-a796-65255f4f5ea6

import Mathlib
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_7d.hex_bb.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInhab
import Definitions.hex_08.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockExtensionArithVarStatement
import Definitions.hex_8e.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineIsomorphismGroupoidLawsStatement
import Definitions.hex_a6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LineIsomorphismDefectFunctionStatement
import Definitions.hex_fd.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockJoinInclusionsCompatStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Definitions.hex_97.hex_06.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CommonResolutionPotentialComparisonStatement
import Definitions.hex_15.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionCoversComplexPointsStatement
import Definitions.hex_a9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicRealisationHolomorphicMapStatement
import Definitions.hex_c6.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvCEqZeroIffOfSameOrbit
import Theorems.hex_92.hex_d4.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_evC_eq_zero_iff_of_sameOrbit
import Theorems.hex_5a.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_Build_evC_rename
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_d9.hex_40.Thm_GlobalTheory_T_block_pullback_herm_line
import Theorems.hex_5b.hex_09.Thm_GlobalTheory_T_log_resolution_covers_complex_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.Build
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K₁ : Type} [Fintype K₁] {ι₁ : K₁ → Type} [∀ k, Fintype (ι₁ k)]
namespace GlobalTheory.CompanionTheory.Ar.Cmp.Build
theorem _root_.solution {κ₁ : K₁ → K} {v₁ : (Σ k, ι₁ k) → Σ k, ι k} (hb : IsBlockMap κ₁ v₁) {P J : Ideal (MRing ι)}
    {D : ℕ} {σ : Type} {S : AnSys D σ} {P₁ : Ideal (MRing ι₁)} (Re : Realis S P₁) (e : imageZ v₁ P = P₁)
    (R : AnLogRes P J D) {π : R.X → S.X}
    (hπ : ∀ (x : R.X) (x₁ : Re.R.X), SameOrbit (Re.R.lift x₁ x₁) (fun p => R.lift x x (v₁ p)) → π x = Re.π x₁)
    {γ : MRing ι₁} {c : K₁ → ℕ} (hγ : IsMultiHomog γ c)
    (hz : ∀ x, Re.π x ∈ bdry S.s → evC (Re.R.lift x x) γ = 0) (x : R.X) (hx : π x ∈ bdry S.s) :
    evC (R.lift x x) (rename v₁ γ) = 0 := by
  have hmem : (fun p => R.lift x x (v₁ p)) ∈ mcPts P₁ :=
    e ▸ (GlobalTheory.T.block_pullback_herm_line K₁ ι₁ K ι κ₁ v₁ hb).2.2.1 P _ (R.mem x x (R.mem_U x))
  obtain ⟨x₁, hx₁⟩ := GlobalTheory.T.log_resolution_covers_complex_points K₁ ι₁ P₁ _ D Re.R Re.arith _ hmem
  rw [evC_rename, ← evC_eq_zero_iff_of_sameOrbit hγ hx₁]
  exact hz x₁ (hπ x x₁ hx₁ ▸ hx)
end GlobalTheory.CompanionTheory.Ar.Cmp.Build
