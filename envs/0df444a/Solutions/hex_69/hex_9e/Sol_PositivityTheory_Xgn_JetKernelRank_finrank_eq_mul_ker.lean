-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.finrank_eq_mul_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:36:32.599565+00:00
-- url     : https://prove2.me/submissions/3a5a6625-a6e0-46e3-8b1c-93d1018e1682

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
open Module
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution {k V : Type} [Field k] (p : ℕ) [CharP k p] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (X D : V →ₗ[k] V) (h : ∀ v, D (X v) = X (D v) + v) (hp : X ^ p = 0) :
    finrank k V = p * finrank k (LinearMap.ker X) := by
  have h1 : ∀ (n : ℕ) v, D ((X ^ (n + 1)) v) = (X ^ (n + 1)) (D v) + ((n + 1 : ℕ) : k) • (X ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simp [h]
    | succ n ih =>
      intro v
      rw [pow_succ' X (n + 1), Module.End.mul_apply, h, ih, Module.End.mul_apply, map_add, map_smul,
        ← Module.End.mul_apply X (X ^ n), ← pow_succ', Nat.cast_succ (n + 1), add_smul, one_smul, add_assoc]
  have h2 : ∀ j, j < p → LinearMap.ker X ≤ LinearMap.range (X ^ j) := by
    intro j
    induction j with
    | zero => intro _ v _; exact ⟨v, by simp⟩
    | succ j ih =>
      intro hj v hv
      obtain ⟨w, rfl⟩ := ih (by omega) hv
      have e : (X ^ (j + 1)) w = 0 := by rw [pow_succ', Module.End.mul_apply]; exact hv
      have e2 := h1 j w
      rw [e, map_zero] at e2
      have hne : ((j + 1 : ℕ) : k) ≠ 0 := fun h0 =>
        absurd (Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff k p _).1 h0)) (by omega)
      refine ⟨-(((j + 1 : ℕ) : k)⁻¹ • D w), ?_⟩
      rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left e2.symm, smul_neg, neg_neg, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
  have h3 : ∀ j, j < p → finrank k (LinearMap.range (X ^ j)) =
      finrank k (LinearMap.range (X ^ (j + 1))) + finrank k (LinearMap.ker X) := by
    intro j hj
    have := (X.domRestrict (LinearMap.range (X ^ j))).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp, LinearMap.ker_domRestrict,
      (Submodule.comapSubtypeEquivOfLe (h2 j hj)).finrank_eq] at this
    rw [← this, pow_succ']; rfl
  have h4 : ∀ j, j ≤ p → finrank k V = finrank k (LinearMap.range (X ^ j)) + j * finrank k (LinearMap.ker X) := by
    intro j
    induction j with
    | zero => intro _; rw [pow_zero, Module.End.one_eq_id, LinearMap.range_id, finrank_top]; simp
    | succ j ih => intro hj; rw [ih (by omega), h3 j (by omega)]; ring
  have := h4 p le_rfl
  rwa [hp, LinearMap.range_zero, finrank_bot, zero_add] at this
end PositivityTheory.Xgn.JetKernelRank
