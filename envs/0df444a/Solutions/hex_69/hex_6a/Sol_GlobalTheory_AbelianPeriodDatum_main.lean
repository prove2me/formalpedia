-- Prove2me | solution 1 for GlobalTheory.AbelianPeriodDatum.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:09:06.284298+00:00
-- url     : https://prove2.me/submissions/3e77e658-5b30-42e1-b1d0-7a3b91293b9e

import Mathlib
import Definitions.hex_ef.hex_e3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartFH
import Definitions.hex_0c.hex_c7.Def_ReciprocityTheory_DualLattices_TowerZeroSurjective
import Definitions.hex_f4.hex_79.Def_ReciprocityTheory_DualLattices_LinPairStatement
import Definitions.hex_ab.hex_00.Def_ReciprocityTheory_DualLattices_LengthDegreeAbelianVariety
import Definitions.hex_ac.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_LePreimageOfNil
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_59.hex_e7.Def_ReciprocityTheory_DualLattices_SubMemOfCompat
import Definitions.hex_11.hex_56.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_GenericFiberCubeInclusion
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Definitions_TeichmullerDepth_IsEigBasisIff
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_8a.hex_15.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextValAxioms
import Definitions.hex_0e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_GrpPullbackSquareProductLift
import Definitions.hex_ff.hex_38.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsBXOfFactorSystems
import Definitions.hex_70.hex_94.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PointsFibreProduct
import Definitions.hex_b6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TransportRightSmulFrame
import Definitions.hex_93.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MulEqZeroOfSqZero
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_bc.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawProduct
import Definitions.hex_bd.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NilpotentCoordinates
import Definitions.hex_7f.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsCompatibleBasis
import Definitions.hex_de.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ModPToValuationResidueFieldSurjective
import Definitions.hex_78.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_InvariantGeneratorDescendsMulN
import Definitions.hex_08.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextPairingNondegenerateGeometricFibre
import Definitions.hex_ec.hex_91.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_TorsionInvariantDescendsFibre
import Definitions.hex_cd.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ProdCocycleMul
import Definitions.hex_66.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PairingNondegenerateIntegralTorsion
import Definitions.hex_f9.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_PointsDivisibleAndTorsionOfValuationIntegers
import Definitions.hex_bb.hex_44.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_NonemptyIsBiextOfCubeGen
import Definitions.hex_aa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPeriodTowerDatumOfAbelianSchemeSymmetricBu
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_0d.hex_a9.Thm_GlobalTheory_BXOf_main
import Theorems.hex_08.hex_4b.Thm_GlobalTheory_BiextSym_main
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_44.hex_19.Thm_GlobalTheory_FinOf_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_cb.hex_e7.Thm_GlobalTheory_FormalChartOf_e_zero
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_8c.hex_4e.Thm_GlobalTheory_GroupPointsBX_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_dd.hex_e9.Thm_GlobalTheory_NilCoord_nilpotent_coordinates
import Theorems.hex_9a.hex_bb.Thm_GlobalTheory_PadicOrderAction_main
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_e5.hex_09.Thm_GlobalTheory_PeriodDatum_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_be.hex_a1.Thm_GlobalTheory_SmoothNilLift_main
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_da.hex_a2.Thm_GlobalTheory_TorsionGen_main
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_05.hex_87.Thm_GlobalTheory_WdAinf_ainf_thetaQuotRing_isLocalRing
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_89.hex_b1.Thm_GlobalTheory_adjBase
import Theorems.hex_c0.hex_1c.Thm_GlobalTheory_adjPoints
import Theorems.hex_61.hex_9e.Thm_GlobalTheory_biext_pairing_nondegenerate_geometric_fibre
import Theorems.hex_b5.hex_58.Thm_GlobalTheory_biext_val_axioms
import Theorems.hex_dd.hex_d4.Thm_GlobalTheory_bx_frame_pairing_adj
import Theorems.hex_93.hex_59.Thm_GlobalTheory_exists_BX_of_factorSystems
import Theorems.hex_10.hex_55.Thm_GlobalTheory_exists_oAdj_of_rosatiAdjoint
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_43.hex_29.Thm_GlobalTheory_invariantGenerator_descends_mulN
import Theorems.hex_c2.hex_b4.Thm_GlobalTheory_nonempty_isBiext_of_cube_gen
import Theorems.hex_66.hex_bb.Thm_GlobalTheory_pairing_nondegenerate_integral_torsion
import Theorems.hex_d9.hex_69.Thm_GlobalTheory_points_divisible_and_torsion_of_valuation_integers
import Theorems.hex_63.hex_64.Thm_GlobalTheory_points_fibre_product
import Theorems.hex_bc.hex_84.Thm_GlobalTheory_torsion_invariant_descends_fibre
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_9a.hex_b9.Thm_ReciprocityTheory_PGsh_FP_ext
import Theorems.hex_6f.hex_d3.Thm_ReciprocityTheory_PGsh_L2_e_zero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AbelianPeriodDatum
section SlopeTestRemainingChoices
variable {R₀ : Type} [CommRing R₀] {G : Over (Spec (CommRingCat.of R₀))} [GrpObj G] {B : BX R₀}
  {e : ∀ R : LAlg R₀, B.G R → (sp (R₀ := R₀) (R : Type) ⟶ G)}
private theorem e_zero (hm : ∀ R x y, e R (x + y) = e R x * e R y) (R : LAlg R₀) : e R 0 = 1 := by
  have h := hm R 0 0
  rw [add_zero] at h
  exact left_eq_mul.1 h
private theorem e_nsmul (hm : ∀ R x y, e R (x + y) = e R x * e R y) (R : LAlg R₀) (n : ℕ) (x : B.G R) :
    e R (n • x) = e R x ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, e_zero hm]
  | succ n ih => rw [succ_nsmul, hm, ih, pow_succ]
private theorem divisible_and_card [IsCommMonObj G] (hb : ∀ R, Function.Bijective (e R))
    (hm : ∀ R x y, e R (x + y) = e R x * e R y) (O : LAlg R₀) (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) [Algebra (O : Type) C] [Algebra R₀ C] [IsScalarTower R₀ (O : Type) C] (p : ℕ)
    (hv : v.Integers (O : Type)) (hf : IsFinite ((𝟙 G) ^ p : G ⟶ G).left) (hs : Surjective ((𝟙 G) ^ p : G ⟶ G).left) :
    (∀ x : B.G O, ∃ y, p • y = x) ∧
      Nat.card {x : B.G O // p • x = 0} = Nat.card {z : sp (R₀ := R₀) C ⟶ G // z ^ p = 1} := by
  obtain ⟨h₁, h₂⟩ := GlobalTheory.points_divisible_and_torsion_of_valuation_integers G O C v p hv hf hs
  have tors : ∀ x : B.G O, p • x = 0 ↔ e O x ^ p = 1 := fun x => by
    rw [← e_nsmul hm, ← e_zero hm O]
    exact (hb O).1.eq_iff.symm
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := h₁ (e O x)
    obtain ⟨y, rfl⟩ := (hb O).2 y
    exact ⟨y, (hb O).1 ((e_nsmul hm O p y).trans hy)⟩
  · refine Nat.card_congr (Equiv.ofBijective
      (fun x => ⟨spMap (IsScalarTower.toAlgHom R₀ (O : Type) C) ≫ e O x.1, ?_⟩) ⟨fun x y hxy => ?_, fun z => ?_⟩)
    · rw [← MonObj.comp_pow, (tors _).1 x.2, MonObj.comp_one]
    · have hxy' : spMap (IsScalarTower.toAlgHom R₀ (O : Type) C) ≫ e O x.1 =
          spMap (IsScalarTower.toAlgHom R₀ (O : Type) C) ≫ e O y.1 := congrArg Subtype.val hxy
      have hz : (spMap (IsScalarTower.toAlgHom R₀ (O : Type) C) ≫ e O y.1) ^ p = 1 := by
        rw [← MonObj.comp_pow, (tors _).1 y.2, MonObj.comp_one]
      exact Subtype.ext ((hb O).1 ((h₂ _ hz).unique ⟨(tors _).1 x.2, hxy'⟩ ⟨(tors _).1 y.2, rfl⟩))
    · obtain ⟨y, ⟨hy, hy'⟩, -⟩ := h₂ z.1 z.2
      obtain ⟨y, rfl⟩ := (hb O).2 y
      exact ⟨⟨y, (tors y).2 hy⟩, Subtype.ext hy'⟩
private theorem ring_laws (hb : ∀ R, Function.Bijective (e R))
    (hm : ∀ R x y, e R (x + y) = e R x * e R y) (O : LAlg R₀)
    (G' : Over (Spec (CommRingCat.of (O : Type)))) [GrpObj G'] [IsCommMonObj G'] (φ : G'.left ⟶ G.left)
    (gp : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsGrpPullback G' G (Spec.map (CommRingCat.ofHom (algebraMap R₀ (O : Type)))) φ)
    (O₀ : Type) [CommRing O₀] (cj : O₀ → O₀) (ρ : ReciprocityTheory.ChartRestriction.G.Out.RingAct G' O₀) (Ad : O₀ → OAdj B O)
    (ha : ∀ a {R : LAlg R₀} (s : LHom O R) (x : B.G R)
      (x' : Over.mk (Spec.map (CommRingCat.ofHom s.1.toRingHom)) ⟶ G'),
      x'.left ≫ φ = (e R x).left → (x' ≫ ρ.act a).left ≫ φ = (e R ((Ad a).a.f s x)).left)
    (hab : ∀ a {R : LAlg R₀} (s : LHom O R) (x : B.G R)
      (x' : Over.mk (Spec.map (CommRingCat.ofHom s.1.toRingHom)) ⟶ G'),
      x'.left ≫ φ = (e R x).left → (x' ≫ ρ.act (cj a)).left ≫ φ = (e R ((Ad a).ab.f s x)).left) :
    (∀ a, (Ad a).ab = (Ad (cj a)).a) ∧
    (∀ {R : LAlg R₀} (s : LHom O R) (x : B.G R), (Ad 1).a.f s x = x ∧
      ∀ a b, (Ad (a + b)).a.f s x = (Ad a).a.f s x + (Ad b).a.f s x ∧
        (Ad (a * b)).a.f s x = (Ad a).a.f s ((Ad b).a.f s x)) := by
  choose E hE using fun (R : LAlg R₀) (s : LHom O R) => GlobalTheory.adjPoints gp _ _ (GlobalTheory.adjBase s)
  have hl : ∀ R s x, ((E R s).symm (e R x)).left ≫ φ = (e R x).left := fun R s x =>
    (hE R s _).symm.trans (congrArg (fun q => q.left) ((E R s).apply_symm_apply _))
  have inj : ∀ R (x y : B.G R), (e R x).left = (e R y).left → x = y := fun R x y h =>
    (hb R).1 (Over.OverMorphism.ext h)
  refine ⟨fun a => ?_, fun {R} s x => ⟨?_, fun a b => ⟨?_, ?_⟩⟩⟩
  · have h : ∀ {R : LAlg R₀} (s : LHom O R), (Ad a).ab.f s = (Ad (cj a)).a.f s := fun {R} s =>
      AddMonoidHom.ext fun x => inj R _ _ ((hab a s x _ (hl R s x)).symm.trans (ha (cj a) s x _ (hl R s x)))
    generalize (Ad a).ab = u at h
    generalize (Ad (cj a)).a = w at h
    obtain ⟨u, hu⟩ := u
    obtain ⟨w, hw⟩ := w
    obtain rfl : @u = @w := funext fun R => funext fun s => h s
    rfl
  · refine inj R _ _ ((ha 1 s x _ (hl R s x)).symm.trans ?_)
    rw [ρ.map_one, Category.comp_id]
    exact hl R s x
  · refine inj R _ _ ((ha (a + b) s x _ (hl R s x)).symm.trans ?_)
    have h₁ : e R ((Ad a).a.f s x) = E R s ((E R s).symm (e R x) ≫ ρ.act a) :=
      Over.OverMorphism.ext ((ha a s x _ (hl R s x)).symm.trans (hE R s _).symm)
    have h₂ : e R ((Ad b).a.f s x) = E R s ((E R s).symm (e R x) ≫ ρ.act b) :=
      Over.OverMorphism.ext ((ha b s x _ (hl R s x)).symm.trans (hE R s _).symm)
    have h₃ : (E R s).symm (e R x) ≫ ρ.act (a + b) =
        ((E R s).symm (e R x) ≫ ρ.act a) * ((E R s).symm (e R x) ≫ ρ.act b) := by
      rw [ρ.map_add]
      exact MonObj.comp_mul _ _ _
    rw [hm, h₁, h₂, h₃]
    exact (hE R s _).symm.trans (congrArg (fun q => q.left) (map_mul (E R s) _ _))
  · refine inj R _ _ ((ha (a * b) s x _ (hl R s x)).symm.trans ?_)
    rw [ρ.map_mul, ← Category.assoc]
    exact ha a s _ _ (ha b s x _ (hl R s x))
end SlopeTestRemainingChoices
end GlobalTheory.AbelianPeriodDatum
end

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry TensorProduct Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open ReciprocityTheory.PGsh ReciprocityTheory.PGsh.Up ReciprocityTheory.PGsh.Be2 GlobalTheory.ChF
open ReciprocityTheory.ChartRestriction.G.Chart (sp spMap)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbelianPeriodDatum
namespace GlobalTheory.AbelianPeriodDatum
theorem _root_.solution : (∀ (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal} (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (hv : v.Integers O) (ε : PreTilt O p) (hε : IsPrimitiveRoot (((frobeniusEquiv (PreTilt O p) p).symm ε).untilt) p) (g : ℕ) (G : Over (Spec (CommRingCat.of (Ainf.R0 p O ε)))) [GrpObj G] [IsCommMonObj G] (P : ReciprocityTheory.ChartRestriction.G.Semi.LB (G ⊗ G).left), ReciprocityTheory.ChartRestriction.G.Semi.IsAbelianScheme G → SmoothOfRelativeDimension g G.hom → P.IsLB → (∃ θ : LB.Gen (Theta (G ⊗ G) P), θ.IsGen) → (∃ t : (P.pull (lift (1 : G ⟶ G) (𝟙 G)).left).Gen, t.IsGen) → (∃ t : (P.pull (lift (𝟙 G) (1 : G ⟶ G)).left).Gen, t.IsGen) → ReciprocityTheory.ChartRestriction.G.Geo.Tor.LBIso P (P.pull (lift (snd G G) (fst G G)).left) → IsFinite ((𝟙 G) ^ p : G ⟶ G).left → Flat ((𝟙 G) ^ p : G ⟶ G).left → Surjective ((𝟙 G) ^ p : G ⟶ G).left → ∀ [Algebra ((Ainf.ainfTowerL p O hv ε hε).O : Type) C] [Algebra (Ainf.R0 p O ε) C] [IsScalarTower (Ainf.R0 p O ε) ((Ainf.ainfTowerL p O hv ε hε).O : Type) C], v.Integers ((Ainf.ainfTowerL p O hv ε hε).O : Type) → (∀ x : sp (R₀ := (Ainf.R0 p O ε)) C ⟶ G, (∃ t : (P.pull (lift (snd G (sp (R₀ := (Ainf.R0 p O ε)) C) ≫ x) (fst G (sp (R₀ := (Ainf.R0 p O ε)) C))).left).Gen, t.IsGen) → x = 1) → Nat.card {z : sp (R₀ := (Ainf.R0 p O ε)) C ⟶ G // z ^ p = 1} = p ^ (2 * g) → ∀ (G' : Over (Spec (CommRingCat.of ((Ainf.ainfTowerL p O hv ε hε).O : Type)))) [GrpObj G'] [IsCommMonObj G'] (φ : G'.left ⟶ G.left) (φ₂ : (G' ⊗ G').left ⟶ (G ⊗ G).left), ReciprocityTheory.ChartRestriction.G.Semi.IsAbelianScheme G' → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsGrpPullback G' G (Spec.map (CommRingCat.ofHom (algebraMap (Ainf.R0 p O ε) ((Ainf.ainfTowerL p O hv ε hε).O : Type)))) φ → ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsSquare φ φ₂ → ∀ [Algebra ℤ_[p] ((Ainf.ainfTowerL p O hv ε hε).O : Type)] (O₀ : Type) [CommRing O₀] (cj : O₀ ≃ₐ[ℤ] O₀) (ρ : ReciprocityTheory.ChartRestriction.G.Out.RingAct G' O₀), (∀ a, cj (cj a) = a) → (∀ a, (∃ t : ReciprocityTheory.ChartRestriction.G.Semi.LB.Gen (ReciprocityTheory.ChartRestriction.G.Semi.LB.LinComb P (K := Fin 2) ![(lift (fst G' G' ≫ ρ.act a) (snd G' G')).left ≫ φ₂, (lift (fst G' G') (snd G' G' ≫ ρ.act (cj a))).left ≫ φ₂] ![1, -1]), t.IsGen)) → ∃ (B : BX (Ainf.R0 p O ε)) (e : ∀ R : LAlg (Ainf.R0 p O ε), B.G R → (sp (R₀ := (Ainf.R0 p O ε)) (R : Type) ⟶ G)) (Ad : O₀ → OAdj B (Ainf.ainfTowerL p O hv ε hε).O), (∀ R, Function.Bijective (e R)) ∧ (∀ R x y, e R (x + y) = e R x * e R y) ∧ (∀ {R S : LAlg (Ainf.R0 p O ε)} (f : LHom R S) (x : B.G R), e S (B.map f x) = spMap f.1 ≫ e R x) ∧ (∀ a, (∀ {R : LAlg (Ainf.R0 p O ε)} (s : LHom (Ainf.ainfTowerL p O hv ε hε).O R) (x : B.G R) (x' : Over.mk (Spec.map (CommRingCat.ofHom s.1.toRingHom)) ⟶ G'), x'.left ≫ φ = (e R x).left → (x' ≫ ρ.act a).left ≫ φ = (e R ((Ad a).a.f s x)).left)) ∧ ∃ (Dt : DualTower (Ainf.ainfTowerL p O hv ε hε)) (D : Dat p g B (Ainf.ainfTowerL p O hv ε hε) Dt (ℤ_[p] ⊗[ℤ] O₀) (Algebra.TensorProduct.congr (AlgEquiv.refl : ℤ_[p] ≃ₐ[ℤ_[p]] ℤ_[p]) cj) (Ainf.ainfTowerL p O hv ε hε).c), D.H.P = 0 ∧ D.H.PL = 0 ∧ (∀ a {R S : LAlg (Ainf.R0 p O ε)} (s : LHom (Ainf.ainfTowerL p O hv ε hε).O R) (π : LHom R S) (hπ : π.SqZero) (l : Fin g) (i : π.ker) (m : Fin g → π.ker), (∀ k, (m k : (R : Type)) = s.1 (D.H.ρL (1 ⊗ₜ[ℤ] a) k l) * i) → (Ad a).a.f s (B.tg π hπ (D.ch.gb l ⊗ₜ[(Ainf.R0 p O ε)] i)) = B.tg π hπ (∑ k, D.ch.gb k ⊗ₜ[(Ainf.R0 p O ε)] m k)) ∧ ∀ a j n, (Ad a).a.f (LHom.id (Ainf.ainfTowerL p O hv ε hε).O) (D.L.τ j n) = ∑ k, (PadicInt.toZModPow (n + 1) (D.H.ρ (1 ⊗ₜ[ℤ] a) k j)).val • D.L.τ k n) := by
  intro p _ C _ _ _ v O _ _ _ _ hv ε hε g G _ _ P hA hsm hP hθ h1 h2 hsym hf hfl hsu _ _ _ hvi hnd hcard
    G' _ _ φ φ₂ hA' gp sq _ O₀ _ cj ρ hcj hros
  haveI : IsLocalRing (Ainf.R0 p O ε) := GlobalTheory.WdAinf.ainf_thetaQuotRing_isLocalRing p O hv ε hε
  obtain ⟨β⟩ := GlobalTheory.nonempty_isBiext_of_cube_gen _ G hA P hP hθ h1 h2
  obtain ⟨s, hs⟩ := GlobalTheory.BiextSym.main GlobalTheory.globalFns_holds _ G hA P β hsym
  obtain ⟨B, e, hb, hm, hn, b, J, hJ, ha1, ha2⟩ := @GlobalTheory.BXOf.main
    (@GlobalTheory.GroupPointsBX.main (@GlobalTheory.NilCoord.nilpotent_coordinates) (@GlobalTheory.points_fibre_product))
    (@GlobalTheory.exists_BX_of_factorSystems) _ _ G _ _ _ g hsm P β s hs
  have hAd := fun a : O₀ => @GlobalTheory.exists_oAdj_of_rosatiAdjoint (@GlobalTheory.bx_frame_pairing_adj) GlobalTheory.biext_val_axioms
    GlobalTheory.globalFns_holds _ _ G _ _ P β B e b J hb hm hn hJ ha1 ha2 (Ainf.ainfTowerL p O hv ε hε).O G' _ _ φ φ₂ hA' gp sq
    (ρ.act a) (ρ.act (cj a)) (ρ.hom a) (ρ.hom (cj a)) (hros a)
  choose Ad ha hab using hAd
  obtain ⟨hadj, hring⟩ := ring_laws hb hm _ G' φ gp O₀ cj ρ Ad ha hab
  obtain ⟨hdiv, hc⟩ := divisible_and_card hb hm (Ainf.ainfTowerL p O hv ε hε).O C v p hvi hf hsu
  have hsmooth : Smooth G.hom := SmoothOfRelativeDimension.smooth g G.hom
  have hpair := @GlobalTheory.pairing_nondegenerate_integral_torsion (@GlobalTheory.bx_frame_pairing_adj)
    (GlobalTheory.biext_pairing_nondegenerate_geometric_fibre
      (GlobalTheory.invariantGenerator_descends_mulN GlobalTheory.torsion_invariant_descends_fibre)
      (GlobalTheory.TorsionGen.main GlobalTheory.biext_val_axioms))
    (@GlobalTheory.points_divisible_and_torsion_of_valuation_integers) GlobalTheory.biext_val_axioms
    _ _ G _ _ P β B e b J hb hm hn hJ ha1 ha2 (Ainf.ainfTowerL p O hv ε hε).O C _ _ _ v _ _ _ p
    (Fact.out : p.Prime).ne_zero hvi hsmooth hf hfl hsu hnd
  exact ⟨B, e, Ad, hb, hm, hn, ha, GlobalTheory.PeriodDatum.main p O hv ε hε g G B e hb hm hn hsm hf hfl hdiv
    (hc.trans hcard) hpair O₀ cj Ad hadj hcj hring⟩
end GlobalTheory.AbelianPeriodDatum
