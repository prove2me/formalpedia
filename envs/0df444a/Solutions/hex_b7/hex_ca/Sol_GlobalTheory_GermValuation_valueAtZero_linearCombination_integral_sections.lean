-- Prove2me | solution 1 for GlobalTheory.GermValuation.valueAtZero_linearCombination_integral_sections
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:27.80506+00:00
-- url     : https://prove2.me/submissions/33e86763-3b47-4cb1-bc09-7d4438ffd2e1

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_75.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGe
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2b.hex_14.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroOfSectionValue
import Definitions.hex_d2.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ValueAtZeroLinearCombinationIntegralSections
import Theorems.hex_c4.hex_81.Thm_GlobalTheory_GermValuation_sval_of_secLin
import Theorems.hex_1d.hex_61.Thm_GlobalTheory_ExpansionValueZero_cst_comp
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_ExpansionValueZero_cst_sum
import Theorems.hex_03.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_toUnit_TK_left
import Theorems.hex_c3.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_fst
import Theorems.hex_b5.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_GC_zF_prB
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_ad.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS ev)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GermValuation
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
namespace GlobalTheory.GermValuation
theorem _root_.solution {k : ℕ} {α : D.toPre.X}
    {s : LB.Sec (LB.LinComb D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k))} {l : ℕ} {c : Fin l → F}
    {g : Fin l → D.toPre.SecB k α}
    (hs : GeneratorPullback.SecLin D.toPre.P.L (DegPre.famφ D.toPre F α) (DegPre.famε k) s (D.toPre.famφB α) (DegPre.famε k) g
      (DegPre.prB D.toPre F).left (fun i => scal (fst (TF (R := V) F) D.toPre.P.A).left (c i)))
    (a : Fin l → V)
    (ha : ∀ i (Z : Scheme.{0}) (r : Z ⟶ Sp V) (z : Z) (J), Good D.toPre.P.L z J →
      sval (g i) (r ≫ eSec D.toPre.P.A) z J = cst r z (a i) * (val (L := D.toPre.P.L) D.toPre.rig r z J ^ k).val)
    (z : (TF (R := V) F).left) {J} (hJ : Good D.toPre.P.L z J) :
    sval s (DegPre.zF D.toPre F).left z J =
      cst (V := F) (Z := (TF (R := V) F).left) (𝟙 _) z (∑ i, c i * TWO.algVF (V := V) (F := F) (a i)) *
      (val (Z := (TF (R := V) F).left) D.toPre.rigK (jFK (R := V) F) z J ^ k).val := by
  have hz : (DegPre.zF D.toPre F).left ≫ (DegPre.prB D.toPre F).left =
      (jFK (R := V) F ≫ jK V) ≫ eSec D.toPre.P.A := GC.zF_prB D.toPre F
  have hK : (toUnit (TK V)).left = jK V := GC.toUnit_TK_left
  rw [sval_of_secLin hs _ z hJ, ExpansionValueZero.cst_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hz, ha i _ _ z J hJ, H1.cst_mul, _root_.mul_assoc]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·)
    ((ExpansionValueZero.cst_comp _ _ z (a i)).trans (H1.gs_spec _ z _)) (congrArg Units.val (congrArg (· ^ k) ?_)))
  · refine (gs_pull (DegPre.zF D.toPre F).left (fst (TF (R := V) F) D.toPre.P.A).left z ⊤ trivial _).trans ?_
    rw [GC.zF_fst]
    rfl
  · exact ((val_pull hJ D.toPre.rig (toUnit (TK V)).left (jFK (R := V) F)).trans (by rw [hK])).symm
end GlobalTheory.GermValuation
