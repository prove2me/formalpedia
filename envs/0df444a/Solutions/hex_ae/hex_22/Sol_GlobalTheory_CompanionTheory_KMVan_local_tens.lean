-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMVan.local_tens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:26:26.244969+00:00
-- url     : https://prove2.me/submissions/8c7ee609-4dbb-4bd3-8649-201cc4b5d1c7

import Mathlib
import Definitions.hex_74.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BaseCompat
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_c1.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToH0BijectiveOfInitial
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Definitions.hex_61.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomology
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
import Definitions.hex_79.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatOfEtalePoly
import Definitions.hex_57.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGood
import Definitions.hex_03.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCover
import Definitions.hex_9f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpen
import Definitions.hex_9b.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedCohomologyOfFrame
import Definitions.hex_9d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeUniversal
import Definitions.hex_db.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerEnvelopeExpansion
import Definitions.hex_30.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeFiltrationQuotient
import Definitions.hex_c8.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TruncatedEnvelopeTorsionFree
import Definitions.hex_e3.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StdSomeZero
import Definitions.hex_e8.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOfBasicOpenTop
import Theorems.hex_66.hex_a7.Thm_GlobalTheory_CompanionTheory_KMVan_tensD
import Theorems.hex_02.hex_3b.Thm_GlobalTheory_CompanionTheory_KMVan_ladder_tb
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_7f.hex_28.Thm_GlobalTheory_CompanionTheory_LocBC_local_base_change
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_4e.hex_8d.Thm_GlobalTheory_LogCris_IsFirstChernClassOfLineBundle_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.B CrystallineSemistableComparison.Pb DividedPowers CompanionTheory.KM.G4 GlobalTheory.CompanionTheory.KMGys ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.KMGys.Trace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KMVan
open TensorProduct
variable {R : Type} [CommRing R] {C C' : Type 1} [Category.{0} C] [Category.{0} C']
  {Φ : PDF R C} {Λ : Type} [CommRing Λ]
namespace GlobalTheory.CompanionTheory.KMVan
theorem _root_.solution (S : Sc Φ Λ) (Y : Λ) (G : C' ⥤ C) (hu : ∀ T, IsUnit (S.ρ (G.obj T) Y))
    (Q : Poly Φ) (hQ : Q.Crit (fun _ => IdF.bot _) 0) (Q₁ : Poly (Φ.res G)) (hQ₁ : Q₁.Crit (fun _ => IdF.bot _) 0)
    {d : ℕ} (E : Frame Φ d) (E₁ : Frame (Φ.res G) d) (e : E.D ⟶ G.obj E₁.D)
    (he : ∀ (i : Fin d) {T : C'} (s s' : E₁.D ⟶ T), E.τ i (e ≫ G.map s) (e ≫ G.map s') = E₁.τ i s s')
    (h0 : ∀ x, (Φ.A.map e).hom x = 0 → ∃ n : ℕ, S.ρ _ Y ^ n * x = 0)
    (h1 : ∀ y : Φ.A.obj (G.obj E₁.D), ∃ (n : ℕ) (x : Φ.A.obj E.D), (Φ.A.map e).hom x = S.ρ _ Y ^ n * y) (j : ℕ) :
    Tens Λ (N := fun _ : Unit => Localization.Away Y) (M := fun _ => CH.H (Fs S) j)
      (M' := CH.H (Fs (S.loc Y G hu)) j) fun _ n x => (mc S Y G hu n).pull j x := by
  classical
  exact GlobalTheory.CompanionTheory.LocBC.local_base_change (S.mor Y G hu) (S.poly Q) ((S.loc Y G hu).poly Q₁) (S.frame E) ((S.loc Y G hu).frame E₁) e
    (fun i {T} s s' => he i s s') (fun _ _ _ h => h) (ι := Unit) (fun _ => Localization.Away Y)
    (fun _ => LinearMap.id) (fun _ _ => IdF.top _) (fun _ _ => IdF.bot _) (fun _ => IdF.top _) (fun _ => IdF.bot _) 0
    (fun _ => ladder_tb S Q hQ) (ladder_tb (S.loc Y G hu) Q₁ hQ₁) (fun _ n _ => le_top' S Y G hu n)
    (fun _ n _ => le_bot' S Y G hu n) (fun _ _ _ => tensD S Y G hu e h0 h1) j
end GlobalTheory.CompanionTheory.KMVan
