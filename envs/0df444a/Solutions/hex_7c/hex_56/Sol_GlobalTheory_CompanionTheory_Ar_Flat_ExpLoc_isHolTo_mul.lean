-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc.isHolTo_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:59:12.842098+00:00
-- url     : https://prove2.me/submissions/05db9c99-bf44-4e8d-ba6b-4c2d944869d1

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_8f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalHolomorphicExponentialChartStatement
import Definitions.hex_2d.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormPeriodDeterminantStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_db.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToOfComponents
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_38.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFamilyExponentialLocally
import Theorems.hex_97.hex_ee.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLoc_isHolTo_congr
import Theorems.hex_d0.hex_29.Thm_GlobalTheory_HolFibre_isHolTo_comp
import Theorems.hex_5f.hex_a7.Thm_GlobalTheory_HolPullback_isHolTo_of_components
import Theorems.hex_1e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup E'] [NormedSpace ℂ E']
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
theorem _root_.solution {W : Set E} (hW : IsOpen W) (ψ : E → (R →+* ℂ))
    (x y : ∀ w, Over.mk (spMap (ψ w)) ⟶ G) (hx : IsHolTo W fun w => (x w).left)
    (hy : IsHolTo W fun w => (y w).left) : IsHolTo W fun w => (x w * y w).left := by
  have hpb : IsPullback (fst G G).left (snd G G).left G.hom G.hom :=
    IsPullback.of_hasPullback G.hom G.hom
  have hl : IsHolTo W fun w => (lift (x w) (y w)).left := by
    refine HolPullback.isHolTo_of_components E W _ _ _ _ (fst G G).left (snd G G).left G.hom G.hom
      (fun w => (lift (x w) (y w)).left) hpb hW ?_ ?_
    · refine isHolTo_congr hx fun w _ => ?_
      rw [← Over.comp_left, lift_fst]
    · refine isHolTo_congr hy fun w _ => ?_
      rw [← Over.comp_left, lift_snd]
  refine isHolTo_congr (ReciprocityTheory.ChartRestriction.G.PullbackSections.isHolTo_comp hl (μ[G]).left) fun w _ => ?_
  rw [Hom.mul_def, Over.comp_left]
end GlobalTheory.CompanionTheory.Ar.Flat.ExpLoc
