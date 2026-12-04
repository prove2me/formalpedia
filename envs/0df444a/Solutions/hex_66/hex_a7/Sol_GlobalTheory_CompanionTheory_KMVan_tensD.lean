-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KMVan.tensD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:19:32.086248+00:00
-- url     : https://prove2.me/submissions/511daf9a-c232-4962-8d8f-2df927bdf84e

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
import Theorems.hex_40.hex_cc.Thm_GlobalTheory_CompanionTheory_KMVan_tens_of_loc
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (S : Sc Φ Λ) (Y : Λ) (G : C' ⥤ C) (hu : ∀ T, IsUnit (S.ρ (G.obj T) Y)) {D : C} {D' : C'} (e : D ⟶ G.obj D')
    (h0 : ∀ x, (Φ.A.map e).hom x = 0 → ∃ n : ℕ, S.ρ _ Y ^ n * x = 0)
    (h1 : ∀ y : Φ.A.obj (G.obj D'), ∃ (n : ℕ) (x : Φ.A.obj D), (Φ.A.map e).hom x = S.ρ _ Y ^ n * y) :
    Tens Λ (N := fun _ : Unit => Localization.Away Y) (M := fun _ => (Fs S).obj D) (M' := (Fs (S.loc Y G hu)).obj D')
      fun _ n x => (mc S Y G hu n).τ D' (((Fs S).map e).hom x) := by
  have key : ∀ (n : Localization.Away Y) (a : S.site.A.obj D),
      (((mc S Y G hu n).τ D' (((Fs S).map e).hom (GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D a)) : sqM _ _ D').1) =
      Ideal.Quotient.mk _ ((S.loc Y G hu).ρ D' n * (show (Φ.res G).A.obj D' from (Φ.A.map e).hom a)) := fun n a => rfl
  refine tens_of_loc Y _ (((mc S Y G hu 1).τ D').toAddMonoidHom.comp ((Fs S).map e).hom.toAddMonoidHom) ?_ ?_ ?_ ?_
  · intro n x
    obtain ⟨a, rfl⟩ := (GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D).surjective x
    refine Subtype.ext ?_
    change _ = n • ((mc S Y G hu 1).τ D' (((Fs S).map e).hom (GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D a)) : sqM _ _ D').1
    rw [key, key, map_one, one_mul]
    rfl
  · intro b x
    change (mc S Y G hu 1).τ D' (((Fs S).map e).hom (b • x)) = _
    rw [map_smul, LinearMap.map_smulₛₗ]
    rfl
  · intro x hx
    obtain ⟨a, rfl⟩ := (GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D).surjective x
    have h2 := congrArg (fun z : sqM _ _ D' => z.1) hx
    change ((mc S Y G hu 1).τ D' (((Fs S).map e).hom (GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D a)) : sqM _ _ D').1 = 0 at h2
    rw [key, map_one, one_mul] at h2
    have h3 : (Φ.A.map e).hom a = 0 := Ideal.mem_bot.1 (Ideal.Quotient.eq_zero_iff_mem.1 h2)
    obtain ⟨n, hn⟩ := h0 a h3
    refine ⟨n, ?_⟩
    have h4 := (GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D).map_smul (Y ^ n) a
    refine h4.symm.trans ?_
    have : Y ^ n • a = 0 := by
      rw [Algebra.smul_def]
      have e2 : algebraMap Λ (S.site.A.obj D) (Y ^ n) = S.ρ D Y ^ n := map_pow (S.ρ D) Y n
      rw [e2]
      exact hn
    rw [this, map_zero]
  · intro y
    obtain ⟨b, rfl⟩ := (GlobalTheory.CompanionTheory.LocCmp.qE (S.loc Y G hu).site.A D').surjective y
    obtain ⟨n, x, hx⟩ := h1 b
    refine ⟨n, GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D x, Subtype.ext ?_⟩
    change ((mc S Y G hu 1).τ D' (((Fs S).map e).hom (GlobalTheory.CompanionTheory.LocCmp.qE S.site.A D x)) : sqM _ _ D').1 = _
    rw [key, map_one, one_mul]
    have e3 : (S.loc Y G hu).ρ D' (algebraMap Λ (Localization.Away Y) (Y ^ n)) = S.ρ (G.obj D') Y ^ n :=
      (IsLocalization.Away.lift_eq Y (hu D') (Y ^ n)).trans (map_pow _ _ _)
    change Ideal.Quotient.mk _ (show (Φ.res G).A.obj D' from (Φ.A.map e).hom x) = _
    rw [show (show (Φ.res G).A.obj D' from (Φ.A.map e).hom x) = (S.loc Y G hu).ρ D' (algebraMap Λ (Localization.Away Y) (Y ^ n)) * (show (Φ.res G).A.obj D' from b) from hx.trans (by rw [e3])]
    rfl
end GlobalTheory.CompanionTheory.KMVan
