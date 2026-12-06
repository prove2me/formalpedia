-- Prove2me | solution 2 for GlobalTheory.TransUnit.exists_unit_ph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:26:23.667493+00:00
-- url     : https://prove2.me/submissions/dd8c9ea2-6651-420d-9864-724da77d65c4

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_a1.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FormalGroupPointsOfIntegralChartSpec
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_SurjectiveAppTopIntegralModelSquare
import Definitions.hex_fd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_JetFramesDifferByUnitEachOrder
import Definitions.hex_70.hex_52.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPowerSeriesLimitOfCompatibleJetPointsStatement
import Definitions.hex_8c.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SpecPowerSeriesHomExtOfJetsStatement
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantSectionEqLimitChartPointStatement
import Definitions.hex_92.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRingStatement
import Definitions.hex_b5.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativityStatement
import Definitions.hex_56.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_GermSymmetricTranslateFibreEqModelStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalThetaSeriesMulQuadraticPartialsStatement
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EvalIotaSeriesEqQuadraticInversionPartialsStatement
import Definitions.hex_ac.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTranslateUnitSymmetricFormalGroupPoint
import Theorems.hex_94.hex_32.Thm_GlobalTheory_TransUnit_unitSeriesValueThreePoints_smallPoints
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_0e.hex_d2.Thm_GlobalTheory_FrameBiextId_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_68.hex_e4.Thm_GlobalTheory_TransUnit_Sm_sub_gen
import Theorems.hex_75.hex_b5.Thm_GlobalTheory_TransUnit_unitSeriesValueThreePoints_substitution
import Theorems.hex_b0.hex_d4.Thm_P2M_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_zero__bb72846b09b6
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c2.hex_a4.Thm_ReciprocityTheory_ChartRestriction_G_TB_Canon_formalSeriesValueAtThreePoints_eq_ev
import Theorems.hex_28.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gp_pt
import Theorems.hex_8e.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_gt_const_ev_eq
import Theorems.hex_4c.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_triple_points_zero_constant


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.PlaceInt.FormalPts GlobalTheory.LinkRel GlobalTheory.FrameBiextId
open GlobalTheory GlobalTheory.TransUnit
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V]
  {d : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {B : FB V d (𝓞 E)}
  {k n : ℕ}
variable {t : SAB H (Sp V)} {x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G} {X : limO V d 1 ⟶ t.G} (hX : IsLimit x X)
variable {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber V) ⟶ t.G.left)} {uvec : κ → Fin d → V}
  (hc : IsChartG t (𝟙 (Sp V)) d B.G.F B.A.act tg uvec x)
include hX hc
variable {j : t.PP.L.ι} (hj : ⊤ ≤ η[t.G].left ⁻¹ᵁ t.PP.L.U j)
include hj
variable {e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m} {ε₀ : PS V 2 d} (hε : PowGerm.IsEps t x e j ε₀)
include hε
omit hX hc hj hε
namespace GlobalTheory.TransUnit
theorem _root_.solution : (∃ p : (PS V 3 d)ˣ, p.val = B.ph1 ∧ ∀ (n : ℕ) (y z : Sm B n), u3 p 1 y z = 1) ∧
    ∃ p : (PS V 3 d)ˣ, p.val = B.ph2 ∧ ∀ (n : ℕ) (y z : Sm B n), u3 p y 1 z = 1 := by
  have un : ∀ (f : PS V 3 d) (b : Fin 3 → Pt V 2 d), (∀ i, TB.WickVanishing.GP (b i)) → ev b f = 1 → IsUnit f := fun f b hb h => by
    have := congrArg MvPowerSeries.constantCoeff h
    rw [TB.WickVanishing.gt_const_ev_eq _ hb, map_one] at this
    rw [MvPowerSeries.isUnit_iff_constantCoeff, this]
    exact isUnit_one
  have g0 := TB.WickVanishing.gp_pt (k := V) (d := d) (0 : Fin 2)
  have g1 := TB.WickVanishing.gp_pt (k := V) (d := d) (1 : Fin 2)
  refine ⟨⟨(un _ _ (TB.WickVanishing.triple_points_zero_constant TB.WickVanishing.gp_zero₂ g0 g1) B.cocycleLeft_zero_fst).unit, rfl, fun n y z => ?_⟩,
    ⟨(un _ _ (TB.WickVanishing.triple_points_zero_constant g0 TB.WickVanishing.gp_zero₂ g1) B.cocycleRight_zero_snd).unit, rfl, fun n y z => ?_⟩⟩
  · have h : u3 (un _ _ (TB.WickVanishing.triple_points_zero_constant TB.WickVanishing.gp_zero₂ g0 g1) B.cocycleLeft_zero_fst).unit (1 : Sm B 2) (Sm.gen B 0) (Sm.gen B 1) = 1 :=
      Units.ext ((unitSeriesValueThreePoints_smallPoints (B := B) _ 0 (gen 0) (gen 1)).trans ((formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleLeft_zero_fst))
    have := congrArg (evU ![y, z]) h
    rwa [← unitSeriesValueThreePoints_substitution, map_one, map_one, Sm.sub_gen, Sm.sub_gen] at this
  · have h : u3 (un _ _ (TB.WickVanishing.triple_points_zero_constant g0 TB.WickVanishing.gp_zero₂ g1) B.cocycleRight_zero_snd).unit (Sm.gen B 0) (1 : Sm B 2) (Sm.gen B 1) = 1 :=
      Units.ext ((unitSeriesValueThreePoints_smallPoints (B := B) _ (gen 0) 0 (gen 1)).trans ((formalSeriesValueAtThreePoints_eq_ev _ _ _ _).trans B.cocycleRight_zero_snd))
    have := congrArg (evU ![y, z]) h
    rwa [← unitSeriesValueThreePoints_substitution, map_one, map_one, Sm.sub_gen, Sm.sub_gen] at this
end GlobalTheory.TransUnit
