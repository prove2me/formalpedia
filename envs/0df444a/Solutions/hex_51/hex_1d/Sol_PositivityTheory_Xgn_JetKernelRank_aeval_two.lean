-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.aeval_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:25:25.95056+00:00
-- url     : https://prove2.me/submissions/ad3e0738-a39e-40f4-a81f-d04389c8ffeb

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
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
noncomputable section
open MvPolynomial Formalism.L2.Pj
variable {k R : Type} [CommRing k] [CommRing R] [Algebra k R]
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution {d : ℕ} (a b : Fin d → R) (ha : ∀ i j, a i * a j = 0) (hb : ∀ i j, b i * b j = 0)
    (P : MvPolynomial (Fin 2 × Fin d) k) :
    aeval (fun q : Fin 2 × Fin d => ![a, b] q.1 q.2) P = algebraMap k R (coeff 0 P) +
      ∑ i, coeff (Finsupp.single (0, i) 1) P • a i + ∑ j, coeff (Finsupp.single (1, j) 1) P • b j +
      ∑ i, ∑ j, coeff (Finsupp.single (0, i) 1 + Finsupp.single (1, j) 1) P • (a i * b j) := by
  have h3 : ∀ i j l, a i * b j * a l = 0 := fun i j l => by rw [mul_right_comm, ha, zero_mul]
  have h4 : ∀ i j l, a i * b j * b l = 0 := fun i j l => by rw [_root_.mul_assoc, hb, mul_zero]
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : ∀ i j : Fin d, ¬ (0 : Fin 2 × Fin d →₀ ℕ) = Finsupp.single (0, i) 1 + Finsupp.single (1, j) 1 := fun i j h => by
      simpa using DFunLike.congr_fun h (0, i)
    simp [coeff_C, (Finsupp.single_ne_zero.2 one_ne_zero).symm, this]
  | add P Q hP hQ => simp only [map_add, hP, hQ, coeff_add, add_smul, Finset.sum_add_distrib]; abel
  | mul_X P n hP =>
    rw [map_mul, hP, aeval_X]
    obtain ⟨l, n⟩ := n
    fin_cases l
    · simp only [add_mul, Finset.sum_mul, smul_mul_assoc, ha, h3, smul_zero, Finset.sum_const_zero, add_zero,
        coeff_mul_X', Fin.zero_eta, Matrix.cons_val_zero]
      rw [Finset.sum_eq_single n (f := fun i => _ • a i), Finset.sum_eq_single n (f := fun i => ∑ j, _ • (a i * b j))]
      · simp [Algebra.smul_def, Finsupp.single_apply, mul_comm]
      · intro b _ hb; simp [Finsupp.single_apply, hb, hb.symm]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, hb, hb.symm]
      · simp
    · simp only [add_mul, Finset.sum_mul, smul_mul_assoc, hb, h4, smul_zero, Finset.sum_const_zero, add_zero,
        coeff_mul_X', Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [Finset.sum_comm, Finset.sum_eq_single n (f := fun i => _ • b i),
        Finset.sum_eq_single n (f := fun j => ∑ i, _ • (a i * b j))]
      · simp [Algebra.smul_def, Finsupp.single_apply, mul_comm]
      · intro b _ hb; simp [Finsupp.single_apply, hb, hb.symm]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, hb, hb.symm]
      · simp
end PositivityTheory.Xgn.JetKernelRank
