-- Prove2me | solution 1 for GlobalTheory.Reg.CellChart.exists_residue_embed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T18:15:14.261035+00:00
-- url     : https://prove2.me/submissions/4b8dbc8e-2c77-47a9-be76-c1e0b952c6c5

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
namespace GlobalTheory.Reg.CellChart
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] {X : Scheme.{0}} (j : Sp A ⟶ X)
    (x : X) (hx : IsGenericPoint x (closure (Set.range j))) :
    Set.range (X.fromSpecResidueField x) ⊆ Set.range j ∧ ∃ β : X.residueField x ⟶ CommRingCat.of (FractionRing A),
      Spec.map β ≫ X.fromSpecResidueField x = spMap (algebraMap A (FractionRing A)) ≫ j := by
  let m : Sp (FractionRing A) ⟶ X := spMap (algebraMap A (FractionRing A)) ≫ j
  have h0 : IsGenericPoint (j (⊥ : PrimeSpectrum A)) (closure (Set.range j)) := by
    have := (genericPoint_spec (Sp A)).image j.continuous
    rw [genericPoint_eq_bot_of_affine (CommRingCat.of A), Set.image_univ] at this
    exact this
  have h1 : x = m (IsLocalRing.closedPoint (FractionRing A)) := by
    refine (hx.eq h0).trans (Eq.trans (congrArg j ?_) (Scheme.Hom.comp_apply _ _ _).symm)
    apply PrimeSpectrum.ext
    show (⊥ : Ideal A) = Ideal.comap (algebraMap A (FractionRing A)) (IsLocalRing.maximalIdeal _)
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.comap_bot_of_injective _ (IsFractionRing.injective A _)]
  refine ⟨(Scheme.range_fromSpecResidueField x).le.trans ?_, ?_⟩
  · rintro _ rfl
    exact ⟨_, (hx.eq h0).symm⟩
  · subst h1
    exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField _ X m⟩
end GlobalTheory.Reg.CellChart
