-- Prove2me | solution 2 for GlobalTheory.SiegelFromSharp.exists_siegelFamily
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T17:08:20.753491+00:00
-- url     : https://prove2.me/submissions/ebe0b95c-2009-47f5-a9c2-d9ab987adfa3

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_8b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsE8IsSharpBasis
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelShapePrimitivityPullbackDescentStatement
import Definitions.hex_f7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGoodThetaComplexClassE8SharpStatement
import Definitions.hex_64.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_E8SharpObjectFibreFromComplexCharZeroStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_25.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NonemptyThetaFamilyOverOpenClosureStatement
import Definitions.hex_b0.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueMapToThetaFamilyOpenPartStatement
import Definitions.hex_13.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaClosureOpenFamilyQprojFlatReducedExtStatement
import Definitions.hex_cd.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeRingKrullDimThetaFamilyGenericFibreStatement
import Definitions.hex_6f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothOfRelativeDimensionOfFlatDedekindTangentLeStatement
import Definitions.hex_5b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelFamilyTangentDimensionBoundStatement
import Definitions.hex_d8.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaObjectEighthPowerPrincipalSiegelStatement
import Definitions.hex_3d.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullbackStatement
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChangeStatement
import Definitions.hex_c8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancelStatement
import Definitions.hex_dc.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerShapeDependsOnlyOnMatricesStatement
import Definitions.hex_fc.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEighthPowerPrincipalSiegelOfDenseStatement
import Definitions.hex_3b.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrincipalSiegelOfGenericPrincipalSpecialAmpleStatement
import Definitions.hex_2f.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsCyclotomicBaseRingInvertingPrimeStatement
import Definitions.hex_72.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSiegelFamilyLocalisationPrimePowerLevel
import Theorems.hex_da.hex_e1.Thm_GlobalTheory_SiegelFromSharp_nonempty_siegelFamily
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_73.hex_dc.Thm_GlobalTheory_MulSplit_IsG_pow
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_74.hex_92.Thm_GlobalTheory_T_existsUnique_map_to_thetaFamily_openPart
import Theorems.hex_8c.hex_fd.Thm_GlobalTheory_T_exists_cyclotomic_base_ring_inverting_prime
import Theorems.hex_3a.hex_f8.Thm_GlobalTheory_T_isGoodThetaComplexClass_E8Sharp
import Theorems.hex_b5.hex_9f.Thm_GlobalTheory_T_nonempty_thetaFamily_over_open_closure
import Theorems.hex_8f.hex_d6.Thm_GlobalTheory_ThetaBundleSym_HasFactor_pow
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_77.hex_f0.Thm_GlobalTheory_VolPoly_IsSec_pow
import Theorems.hex_a0.hex_06.Thm_GlobalTheory_ZM_exists_isE8_isSharpBasis
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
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
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.SiegelFromSharp
namespace GlobalTheory.SiegelFromSharp
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ThetaUnifAV → N0 := by
  intro L1 L2 L3 L4 h p n hh hp hn hodd hnp
  obtain ⟨W, hW, hb⟩ := exists_isE8_isSharpBasis
  obtain ⟨bas, hbas⟩ := hb h
  have hinv : (W + W.transpose) * (W + W.transpose)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [hW.2]; exact isUnit_one)
  let a : (Fin 8 × Fin 8) ⊕ Bool → Matrix (Fin 8) (Fin 8) ℤ :=
    Sum.elim (fun uv => Matrix.single uv.1 uv.2 1)
      (fun e => (W + W.transpose)⁻¹ * (if e then W else W.transpose))
  have hw : (W + W.transpose) * a (.inr true) = W := by
    change _ * (_ * W) = W
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hw' : (W + W.transpose) * a (.inr false) = W.transpose := by
    change _ * (_ * W.transpose) = W.transpose
    rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]
  have hu : ∀ u v, ∃ j, a j = Matrix.single u v 1 := fun u v => ⟨.inl (u, v), rfl⟩
  obtain ⟨Mat, κ, hcl⟩ := GlobalTheory.T.isGoodThetaComplexClass_E8Sharp L1 L2 L3 L4 h _ W _ a _ _ bas hW hbas hw hw' hu
  obtain ⟨j₁, h₁⟩ := hcl n hn hodd
  obtain ⟨j₂, h₂⟩ := GlobalTheory.T.nonempty_thetaFamily_over_open_closure L1 L2 _ _ Mat κ n (.inr true) (.inr false) hn hodd
  obtain ⟨j₃, h₃⟩ := GlobalTheory.T.existsUnique_map_to_thetaFamily_openPart L1 L2 _ _ Mat κ n (.inr true) (.inr false) hn hodd
  obtain ⟨m, hm⟩ : ∃ m, m = j₁ + j₂ + j₃ + 1 := ⟨_, rfl⟩
  have hn3 : 3 ≤ n := by
    have := hn.two_le
    obtain ⟨e, he⟩ := hodd
    omega
  have h3 : 3 ≤ n ^ m := hn3.trans (Nat.le_self_pow (by omega) n)
  obtain ⟨o, _, b, em, j, har, hj, -, hconst⟩ :=
    GlobalTheory.T.exists_cyclotomic_base_ring_inverting_prime n (m * 2) p ((n ^ m) ^ 2) hn hp hnp (by omega) (pow_mul n m 2).symm
  have good := h₁ m (by omega) _ rfl o b em
  obtain ⟨F⟩ := h₂ m (by omega) o b em _ _ har good
  refine ⟨m * 2, hn3.trans (Nat.le_self_pow (by omega) n), ?_⟩
  rw [pow_mul]
  exact nonempty_siegelFamily L1 L2 L3 hh hp hW hbas hw hw' hu h3 hodd.pow j har hj hconst good F
    (h₃ m (by omega) o b em _ _ har good F)
end GlobalTheory.SiegelFromSharp
