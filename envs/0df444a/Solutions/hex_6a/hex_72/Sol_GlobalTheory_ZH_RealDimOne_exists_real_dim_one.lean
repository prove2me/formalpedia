-- Prove2me | solution 1 for GlobalTheory.ZH.RealDimOne.exists_real_dim_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T21:08:20.273094+00:00
-- url     : https://prove2.me/submissions/9fdf86a6-4a68-4fa6-94ec-bc6b2459da31

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_25.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsPrimitiveRootPadicInt
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_cd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsFractionRingOfForallDiv
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Definitions.hex_bc.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemGenusOne
import Theorems.hex_14.hex_d4.Thm_GlobalTheory_ZH_RealDimOne_exists_level_numberField
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_65.hex_a1.Thm_GlobalTheory_AmpleLocal_frac
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_54.hex_60.Thm_GlobalTheory_GenSpread_polAV_spreads_out
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_63.hex_a1.Thm_GlobalTheory_SymBaseChange_hypS_baseChange
import Theorems.hex_80.hex_cd.Thm_GlobalTheory_ThetaReal_exists_thetaSys_real
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_2f.hex_e2.Thm_GlobalTheory_WeierstrassCurve_ellPolAV_g
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_df.hex_e4.Thm_GlobalTheory_ZH_CubeRootAut_exists_hypS
import Theorems.hex_19.hex_00.Thm_GlobalTheory_ZH_DimZero_arithBase_intAway
import Theorems.hex_19.hex_69.Thm_GlobalTheory_ZH_DimZero_isUnit_three_intAway
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ellPolAV_g
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.RealDimOne
open GlobalTheory.TorsionGenerators GlobalTheory.ZH.DimZero NumberField
namespace GlobalTheory.ZH.RealDimOne
theorem _root_.solution : Laws → Laws2 → ∃ (o Ω : Type) (_ : CommRing o) (_ : Field Ω) (_ : Algebra o Ω) (_ : ArithBase o Ω) (S : ThetaSys o Ω), S.g = 1 ∧ S.Big ∧ Nonempty S.Real := by
  intro hL hL2
  obtain ⟨K₀, _, _, _⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K), IsCyclotomicExtension {3} ℚ K :=
    ⟨CyclotomicField 3 ℚ, inferInstance, inferInstance, by
      convert CyclotomicField.isCyclotomicExtension 3 ℚ <;> first | rfl | exact Subsingleton.elim _ _⟩
  have hω := (IsCyclotomicExtension.zeta_spec 3 ℚ K₀).geom_sum_eq_zero (by norm_num)
  obtain ⟨P₀, hg, hS⟩ := CubeRootAut.exists_hypS hL K₀ (IsCyclotomicExtension.zeta 3 ℚ K₀) (by
    rw [← hω]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    ring)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = (3 ^ 5 * (3 ^ 2) ^ 2) ^ 2 := ⟨_, rfl⟩
  have hM₀ : M ≠ 0 := by rw [hM]; positivity
  obtain ⟨K, _, _, j, P, φ, ζ, hζ, h, ⟨lev⟩⟩ := exists_level_numberField hL P₀ hM₀
  have := arithBase_intAway K
  have hS' : HypS P.A P.L :=
    SymBaseChange.hypS_baseChange _ _ _ _ _ φ _ _ P₀.isLB P.isLB h.2.1 h.2.2.symm hS
  have hζ' : IsPrimitiveRoot (ζ : K) M := IsPrimitiveRoot.coe_units_iff.2 hζ
  have : NeZero M := ⟨hM₀⟩
  let ze : (intAway K)ˣ := Units.map (algebraMap (𝓞 K) (intAway K)).toMonoidHom
    (hζ'.toInteger_isPrimitiveRoot.isUnit hM₀).unit
  have hze : ζ = Units.map (algebraMap (intAway K) K).toMonoidHom ze := Units.ext rfl
  have h3 : IsUnit ((3 : ℕ) : intAway K) := by simpa using isUnit_three_intAway K
  have hu : IsUnit (M : intAway K) := by
    rw [hM]
    simp only [Nat.cast_pow, Nat.cast_mul]
    exact ((h3.pow _).mul ((h3.pow _).pow _)).pow _
  have frac : ∀ x : K, ∃ a ∈ (⊥ : Subalgebra (intAway K) K), ∃ b ∈ (⊥ : Subalgebra (intAway K) K), x = a / b :=
    fun x => by
      obtain ⟨a, b, -, h⟩ := IsFractionRing.div_surjective (A := intAway K) x
      exact ⟨_, Subalgebra.algebraMap_mem _ a, _, Subalgebra.algebraMap_mem _ b, h.symm⟩
  obtain ⟨R, P', -, lev', hR, fg, hg', hS'', -⟩ :=
    GenSpread.polAV_spreads_out (intAway K) K ⊥ Subalgebra.fg_bot frac P M ze hu hS' (hze ▸ lev) hL
  obtain ⟨S, ρ, -, -, -, hN, hr, hSg, -⟩ := ThetaReal.exists_thetaSys_real hL hL2 (intAway K) K R fg (fun x => by
      obtain ⟨a, ha, b, hb, e⟩ := frac x
      exact ⟨a, hR ha, b, hR hb, e⟩) P' 3 2 5 ze Nat.prime_three (by decide) le_rfl (by norm_num) h3 hS'' (hM ▸ lev')
  have g1 : S.g = 1 := hSg.trans (hg'.trans (h.1.trans hg))
  refine ⟨_, K, _, _, _, arithBase_intAway K, S, g1, ?_, ⟨ρ⟩⟩
  have a₁ : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) one_le_two (show (1 : ℝ) / 2 ≤ 1 by norm_num)
  have a₂ : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
  have a₃ : (0 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) := by positivity
  have a₄ : (2 : ℝ) ^ ((1 : ℝ) / 2 - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  unfold ThetaSys.Big
  rw [g1, hN, hr]
  simp only [Nat.cast_one, Nat.factorial_one, pow_one]
  refine ⟨?_, ?_, by norm_num⟩
  · push_cast
    linarith
  · push_cast
    linarith
end GlobalTheory.ZH.RealDimOne
