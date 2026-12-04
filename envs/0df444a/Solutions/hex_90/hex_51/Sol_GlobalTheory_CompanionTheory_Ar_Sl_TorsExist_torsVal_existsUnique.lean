-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.TorsExist.torsVal_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T04:05:02.583832+00:00
-- url     : https://prove2.me/submissions/74f03f27-7ec4-49a5-a089-6a73e5254b95

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_1b.hex_93.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueLineBundleSection
import Definitions.hex_44.hex_98.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsPullSnd
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ee.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVDesc
import Definitions.hex_cc.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoAppTopOfIsPullbackOfSurjective
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_71.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionValueUniqueBaseChange
import Theorems.hex_7d.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_exists_torsVal
import Theorems.hex_28.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_torsVal_unique
import Theorems.hex_40.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_torsVal_map
import Theorems.hex_13.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Sl_TorsExist_appTop_surjective
import Theorems.hex_a1.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_cub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.TorsExist
open GlobalTheory.CompanionTheory.Ar.Sl.Transl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {L : Type} [Field L] [NumberField L]
namespace GlobalTheory.CompanionTheory.Ar.Sl.TorsExist
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (L : Type) [Field L] [NumberField L] (D : PPData H L) (n : ℕ) (s : Out.H0 D.t.PP.L n) (F : Type) [Field F] (b : Sp F ⟶ Sp (𝓞 L)) (y : Over.mk b ⟶ D.t.G) (N : ℕ), 1 ≤ N → y ^ N = 1 → (∃! T : F, TorsVal D.t.PP s y N T) ∧ ∀ (F' : Type) [Field F'] (f : F →+* F') (y' : Over.mk (spMap f ≫ b) ⟶ D.t.G) (T : F), y'.left = spMap f ≫ y.left → TorsVal D.t.PP s y N T → TorsVal D.t.PP s y' N (f T) := by
  intro E _ _ _ H L _ _ D n s F _ b y N hN hy
  obtain ⟨T, hT⟩ := exists_torsVal D.t.cub D.t.sym s y hN hy
  exact ⟨⟨T, hT, fun T' hT' => torsVal_unique (appTop_surjective D) _ s y hT' hT⟩,
    fun F' _ f y' T e h => torsVal_map s f y y' e h⟩
end GlobalTheory.CompanionTheory.Ar.Sl.TorsExist
