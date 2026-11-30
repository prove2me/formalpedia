-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.dvd_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:35:19.606634+00:00
-- url     : https://prove2.me/submissions/53b6a754-8ae6-4609-99cc-833f213370c0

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
import Theorems.hex_09.hex_92.Thm_PositivityTheory_Xgn_JetKernelRank_exists_quot
import Theorems.hex_d4.hex_38.Thm_PositivityTheory_Xgn_JetKernelRank_glob
import Theorems.hex_0f.hex_3c.Thm_PositivityTheory_Xgn_JetKernelRank_inv_mul
import Theorems.hex_a2.hex_34.Thm_PositivityTheory_Xgn_JetKernelRank_exists_transl
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open Module TensorProduct Coalgebra Bialgebra WithConv
variable {k H : Type} [Field k] [CommRing H] [HopfAlgebra k H]
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution [IsAlgClosed k] [Module.Finite k H] (p : ℕ) [Fact p.Prime] [CharP k p] {s : ℕ}
    (D : Fin s → H →ₗ[k] k) (hD : ∀ i a b, D i (a * b) = counit (R := k) a * D i b + D i a * counit (R := k) b)
    (hli : LinearIndependent k D) (I : Ideal H) (hI : ∀ i, ∀ a ∈ I, inv (D i) a ∈ I) :
    p ^ s ∣ finrank k (H ⧸ I) := by
  have h1 : ∀ i, D i 1 = 0 := fun i => by simpa using hD i 1 1
  have hs : Function.Surjective (LinearMap.pi D) := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    have e : ∀ v : Fin s → k, f v = ∑ i, f (Pi.single i 1) * v i := fun v => by
      conv_lhs => rw [pi_eq_sum_univ' v]
      simp [mul_comm]
    have := Fintype.linearIndependent_iff.1 hli (fun i => f (Pi.single i 1)) (by
      ext a
      have := hf (LinearMap.mem_range_self _ a)
      rw [LinearMap.mem_ker, e] at this
      simpa using this)
    exact hf0 (LinearMap.ext fun v => by simp [e v, this])
  choose y hy using fun j => hs (Pi.single j 1)
  choose T hT using fun i => exists_quot (k := k) I (inv (D i)) (hI i)
  refine glob p (fun i => inv (D i)) (fun χ => ?_) _ (H ⧸ I) rfl T (fun i c v => ?_)
  · obtain ⟨σ, s1, s2⟩ := exists_transl χ
    refine ⟨fun j => σ (y j - counit (R := k) (y j) • 1), fun j => by rw [s1]; simp, fun i j => ?_⟩
    have := congrFun (hy j) i
    rw [s2, map_sub, map_smul, h1, smul_zero, sub_zero]
    exact this.trans (Pi.single_apply _ _ _)
  · obtain ⟨v, rfl⟩ := I.mkQ_surjective v
    rw [← map_smul I.mkQ, hT, hT, ← map_smul I.mkQ, ← map_smul I.mkQ, ← map_add, smul_eq_mul, inv_mul _ (hD i)]
    rfl
end PositivityTheory.Xgn.JetKernelRank
