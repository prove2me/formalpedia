-- Prove2me | solution 1 for GlobalTheory.SS.ArcInf.TwoVar.of_rel_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:16:14.674815+00:00
-- url     : https://prove2.me/submissions/4e39c855-f4dd-4d01-9c64-e1e407cb7c92

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b2.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LawsChart
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgOverHomSurjective
import Definitions.hex_73.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineUnitChartSmoothGroupSchemeStatement
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasicOpenFactorFieldPointAffineOpenStatement
import Definitions.hex_00.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcQuotientTwoVariableCoordsStatement
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SubstTwoVariablesIdentitiesStatement
import Definitions.hex_90.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLeadingQuotientWeightedArcsStatement
import Definitions.hex_c2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfinitePowCharEqOneOfAdditiveFamilyStatement
import Definitions.hex_2a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOneParameterSubgroupOfRationalFamilyStatement
import Definitions.hex_e4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcExtendsOfRegularSecondAxisStatement
import Definitions.hex_4c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesGenericRelationChainStatement
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedOrderSlopeComparisonStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_be.hex_e4.Thm_GlobalTheory_SS_ArcInf_TwoVar_arc
import Theorems.hex_e9.hex_f8.Thm_GlobalTheory_SS_ArcInf_algOverHom_comp
import Theorems.hex_2a.hex_99.Thm_GlobalTheory_SS_ArcInf_algOverHom_id
import Theorems.hex_dd.hex_4d.Thm_GlobalTheory_SS_ArcInf_eq_of_comp_eq
import Theorems.hex_b5.hex_b5.Thm_GlobalTheory_T_exists_basicOpen_factor_fieldPoint_affineOpen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ArcInf
variable {k : Type} [Field k]
variable {G : Over (Sp k)} [GrpObj G] (a : algOver k (FractionRing (PowerSeries k)) ⟶ G)
variable {a}
variable {A : Type} [CommRing A] [Algebra k A] {j : algOver k A ⟶ G} {ε : A →ₐ[k] k} {r : ℕ} {f : Fin r → A}
  {h : Fin r → MvPowerSeries (Fin 2) k} {d : MvPowerSeries (Fin 2) k}
namespace GlobalTheory.SS.ArcInf
namespace TwoVar
theorem _root_.solution (hc : IsChart G j ε f) (ht : TwoVar j f a h d) {z w : PowerSeries k}
    (hz : PowerSeries.constantCoeff z = 0)
    (hw : PowerSeries.constantCoeff w = 0) (hz0 : z ≠ 0) (hw0 : w ≠ 0)
    (hd : MvPowerSeries.subst (![z, w] : Fin 2 → PowerSeries k) d ≠ 0) (hr : Rel a z w 1) (i : Fin r) :
    ∃ y : PowerSeries k, PowerSeries.constantCoeff y = 0 ∧
      y * MvPowerSeries.subst (![z, w] : Fin 2 → PowerSeries k) d =
      MvPowerSeries.subst (![z, w] : Fin 2 → PowerSeries k) (h i) := by
  obtain ⟨χ, h1, h2⟩ := ht.arc hz hw hz0 hw0 hd
  obtain ⟨b, hb1, hb2⟩ := hr
  obtain ⟨e, he, hl⟩ := GlobalTheory.T.exists_basicOpen_factor_fieldPoint_affineOpen k G A (PowerSeries k) k j b (ev0 k) ε hc.1 (hb2.trans hc.2.1.symm)
  obtain ⟨χ₀, h0⟩ := hl (PowerSeries k) (AlgHom.id k _)
    (PowerSeries.isUnit_iff_constantCoeff.2 (IsUnit.mk0 _ he))
  rw [algOverHom_id, Category.id_comp] at h0
  subst h0
  rw [← Category.assoc, ← algOverHom_comp] at hb1 hb2
  have e1 := eq_of_comp_eq hc.1 (hb1.trans h2)
  have e2 := eq_of_comp_eq hc.1 (hb2.trans hc.2.1.symm)
  refine ⟨χ₀ (f i), (AlgHom.congr_fun e2 (f i)).trans (hc.2.2.2 i), toK_injective ?_⟩
  rw [map_mul, ← h1 i, ← e1, AlgHom.comp_apply]
end TwoVar
end GlobalTheory.SS.ArcInf
