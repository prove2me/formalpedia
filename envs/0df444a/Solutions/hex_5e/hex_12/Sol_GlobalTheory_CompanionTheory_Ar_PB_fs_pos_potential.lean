-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.fs_pos_potential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T18:30:46.686075+00:00
-- url     : https://prove2.me/submissions/90b306c6-5980-48c5-8a9a-78cd0cb83248

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_ee.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsPositiveHermitianLine
import Definitions.hex_be.hex_72.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FubiniStudyMetricSmooth
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_0e.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFubiniStudyPositive
import Theorems.hex_c8.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_PB_PosFs_isPosPot_fs
import Theorems.hex_3f.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepW_fsHerm_isSmoothHerm
import Theorems.hex_5b.hex_19.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isPotential_potOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MRing ι)) (D : ℕ) (R : AnLogRes P ⊤ D), (∀ A : HermLine ι, IsSmoothHerm A → IsPotential R.A (potOf R A)) ∧ IsSmoothHerm (fsHerm ι fun _ => 1) ∧ IsPosPot R.A (potOf R (fsHerm ι fun _ => 1)) :=
  fun K _ ι _ P D R => ⟨fun _ hA => isPotential_potOf R hA,
    GlobalTheory.CompanionTheory.Ar.PB.StepW.fsHerm_isSmoothHerm K ι _, PosFs.isPosPot_fs P D R⟩
end GlobalTheory.CompanionTheory.Ar.PB
