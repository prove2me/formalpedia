-- Prove2me | solution 1 for GlobalTheory.CoverDescent.exists_affine_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:17:52.596843+00:00
-- url     : https://prove2.me/submissions/da8a59dc-5d22-42c1-9b37-198439fb30d0

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FaithfullyFlatPointsBaseChangeDescent
import Definitions.hex_27.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointBaseChangeLaws
import Definitions.hex_e9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramedPointBaseChangeAlgHom
import Definitions.hex_b6.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCoverStatement
import Definitions.hex_0a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoverMulShortThetaSeriesIndepOfFramedLiftStatement
import Definitions.hex_1c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ShortThetaValueExistsUniqueNaturalOfLawsStatement
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_43.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EvaluationLemmaForNablaLevels
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CoverDescent
namespace GlobalTheory.CoverDescent
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f] [Etale f] [Surjective f]
    (R : Type) [CommRing R] (t : Sp R ⟶ X) :
    ∃ (S : Type) (_ : CommRing S) (φ : R →+* S) (t' : Sp S ⟶ Y),
      φ.Finite ∧ φ.Smooth ∧ φ.FaithfullyFlat ∧ t' ≫ f = spMap φ ≫ t := by
  let Z := pullback f t
  let g : Z ⟶ Sp R := pullback.snd f t
  haveI : IsAffine Z := isAffine_of_isAffineHom g
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Z.isoSpec.inv ≫ g)
  have h1 : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have h2 : Smooth (Spec.map φ) := by rw [hφ]; infer_instance
  have h3 : Flat (Spec.map φ) := by rw [hφ]; infer_instance
  have h4 : Surjective (Spec.map φ) := by rw [hφ]; infer_instance
  refine ⟨Γ(Z, ⊤), inferInstance, φ.hom, Z.isoSpec.inv ≫ pullback.fst f t,
    (IsFinite.SpecMap_iff φ).1 h1, (HasRingHomProperty.Spec_iff (P := @Smooth)).1 h2, ?_, ?_⟩
  · rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    exact ⟨(HasRingHomProperty.Spec_iff (P := @Flat)).1 h3, h4.surj⟩
  · change _ = Spec.map φ ≫ t
    rw [hφ, Category.assoc, pullback.condition, Category.assoc]
end GlobalTheory.CoverDescent
