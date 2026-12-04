-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_form_of_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:16:01.012931+00:00
-- url     : https://prove2.me/submissions/3d5b44ae-ab2e-42a5-b337-108cf45866bf

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution {ι R B G : Type} [CommRing R] [CommRing B] [AddCommGroup G]
    [Module (MvPolynomial ι R) G] (φ : R →+* B) (r : ι → B) (μ : B →+ G) (i : ι)
    (hC : ∀ (a : R) (c : B), μ (φ a * c) = (MvPolynomial.C a : MvPolynomial ι R) • μ c)
    (hr : ∀ (j : ι) (c : B), (MvPolynomial.X i : MvPolynomial ι R) • μ (r j * c) =
      (MvPolynomial.X j : MvPolynomial ι R) • μ c) (P : MvPolynomial ι R) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ Q : MvPolynomial ι R, Q.IsHomogeneous n ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ n • μ (MvPolynomial.eval₂Hom φ r P) = Q • μ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun n _ => ⟨MvPolynomial.X i ^ n * MvPolynomial.C a, ?_, ?_⟩⟩
    · simpa using (MvPolynomial.isHomogeneous_X_pow (R := R) i n).mul
        (MvPolynomial.isHomogeneous_C (σ := ι) a)
    · have h := hC a 1
      rw [mul_one] at h
      rw [MvPolynomial.eval₂Hom_C, h, mul_smul]
  | add p q hp hq =>
    obtain ⟨n₁, h₁⟩ := hp
    obtain ⟨n₂, h₂⟩ := hq
    refine ⟨max n₁ n₂, fun n hn => ?_⟩
    obtain ⟨Q₁, a₁, b₁⟩ := h₁ n (le_trans (le_max_left _ _) hn)
    obtain ⟨Q₂, a₂, b₂⟩ := h₂ n (le_trans (le_max_right _ _) hn)
    refine ⟨Q₁ + Q₂, a₁.add a₂, ?_⟩
    rw [map_add, map_add, smul_add, b₁, b₂, add_smul]
  | mul_X p j hp =>
    obtain ⟨n₀, h⟩ := hp
    refine ⟨n₀ + 1, fun n hn => ?_⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨Q, a, b⟩ := h n' (by omega)
    refine ⟨MvPolynomial.X j * Q, ?_, ?_⟩
    · simpa [add_comm] using (MvPolynomial.isHomogeneous_X R j).mul a
    · rw [map_mul, MvPolynomial.eval₂Hom_X', mul_comm (MvPolynomial.eval₂Hom φ r p), pow_succ, mul_smul,
        hr, smul_smul, mul_comm _ (MvPolynomial.X j), mul_smul, b, smul_smul]
end GlobalTheory.CompanionTheory.FormalAlg.Lift
