-- Prove2me | solution 1 for GlobalTheory.DblDegree.dbl_genericPoint_residueDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:33:36.317677+00:00
-- url     : https://prove2.me/submissions/63a86f43-5b0e-454a-89c4-6034f660b44e

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_d0.hex_42.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulAFiniteFlatSurjective
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_5f.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FinrankEqCardKernelPointsOfEtale
import Definitions.hex_8e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsFiniteAndFlatMulAbelianScheme
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_eb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingMapGenericDegree
import Theorems.hex_b9.hex_fb.Thm_GlobalTheory_DblDegree_map_genericPoint_of_surjective
import Theorems.hex_b1.hex_3e.Thm_GlobalTheory_DblDegree_exists_geomPoint_charZero
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_cd.hex_0a.Thm_GlobalTheory_CurveDegreesCompare_finrank_genericPoint
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_a5.hex_a7.Thm_GlobalTheory_GrpTangent_etale_id_pow
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_IsArithVar_isLocallyNoetherian
import Theorems.hex_c7.hex_f5.Thm_GlobalTheory_MulFiniteFlat_pullback_map_mulA
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_bc.hex_7b.Thm_GlobalTheory_PairKernel_mulA_finite_flat_surjective
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_95.hex_55.Thm_GlobalTheory_abMulN_holds
import Theorems.hex_c5.hex_3d.Thm_GlobalTheory_finrank_eq_card_kernel_points_of_etale
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_3b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_isAb_pullback
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open MonoidalCategory CartesianMonoidalCategory MonObj Limits
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DblDegree
namespace GlobalTheory.DblDegree
theorem _root_.solution : ∀ (k : Type) [CommRing k] (S : Scheme.{0}) (p : S ⟶ Sp k),
    IsRegSurf p → ∀ (P : PPAS S) (L : LB P.A.left), IsTheta P L → ∀ [IsIntegral P.A.left],
      dbl P (genericPoint P.A.left) = genericPoint P.A.left ∧
        (dbl P).residueDegree (genericPoint P.A.left) = 4 ^ P.g := by
  intro k _ S p hp P L hL _
  obtain ⟨hfin, hflat, hsurj⟩ :=
    GlobalTheory.PairKernel.mulA_finite_flat_surjective S hL.polAV 2 (by norm_num)
  have i1 : IsFinite (Out.mulA P.A 2).left := hfin
  have i2 : Flat (Out.mulA P.A 2).left := hflat
  have i3 : Surjective (dbl P) := hsurj
  have i4 : IsFinite (dbl P) := hfin
  have i5 : Flat (dbl P) := hflat
  have hgen := map_genericPoint_of_surjective (dbl P)
  refine ⟨hgen, ?_⟩
  rw [← CurveDegreesCompare.finrank_genericPoint (dbl P) hgen]
  have := hp.toIsArithVar.isLocallyNoetherian
  have hsm := P.isAb.smooth
  have : IsLocallyNoetherian P.A.left := LocallyOfFiniteType.isLocallyNoetherian P.A.hom
  have : LocallyOfFinitePresentation (dbl P) := inferInstance
  obtain ⟨K, _, _, _, ⟨t⟩⟩ := exists_geomPoint_charZero hp.toIsArithVar
  let B := (Over.pullback t).obj P.A
  have hB : IsAbelianScheme B := Out.TLinPf.isAb_pullback t P.A P.isAb
  have : IsCommMonObj B := hB.comm
  have : Smooth B.hom := hB.smooth
  have hφ : (Over.pullback t).map (Out.mulA P.A 2) = 𝟙 B ^ 2 :=
    MulFiniteFlat.pullback_map_mulA t P.A 2
  have j1 : IsFinite ((Over.pullback t).map (Out.mulA P.A 2)).left :=
    MorphismProperty.of_isPullback (P := @IsFinite) (AbLaw.MulN.isPullback_baseChange t _) i1
  have hu : IsUnit ((2 : ℕ) : Γ(Spec (CommRingCat.of K), ⊤)) := by
    rw [← map_natCast (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom 2]
    exact (isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 two_ne_zero)).map _
  have j2 : Etale ((Over.pullback t).map (Out.mulA P.A 2)).left := by
    rw [hφ]; exact GrpTangent.etale_id_pow B hu
  have hg : SmoothOfRelativeDimension P.g B.hom := by
    change SmoothOfRelativeDimension P.g (pullback.snd P.A.hom t)
    exact (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
      (IsPullback.of_hasPullback _ _) P.smoothDim
  let o : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ B := 1
  let x : B.left := o.left (⊥ : PrimeSpectrum K)
  rw [(Scheme.Hom.isLocallyConstant_finrank (dbl P)).apply_eq_of_preconnectedSpace
    (genericPoint P.A.left) (pullback.fst P.A.hom t x)]
  have e1 := Scheme.Hom.finrank_of_isPullback _ _ _ _ (AbLaw.MulN.isPullback_baseChange t (Out.mulA P.A 2)) x
  change Scheme.Hom.finrank (Out.mulA P.A 2).left _ = _
  rw [← e1, finrank_eq_card_kernel_points_of_etale K B hB _ x, hφ]
  have e2 : Nat.card {y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ B // y ≫ 𝟙 B ^ 2 = 1} =
      Nat.card {y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ B // y ^ 2 = 1} := by
    refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
    rw [pow_two, pow_two, MonObj.comp_mul, Category.comp_id]
  rw [e2, abMulN_holds K B P.g 2 hB hg (Nat.cast_ne_zero.2 two_ne_zero), pow_mul]
  norm_num
end GlobalTheory.DblDegree
