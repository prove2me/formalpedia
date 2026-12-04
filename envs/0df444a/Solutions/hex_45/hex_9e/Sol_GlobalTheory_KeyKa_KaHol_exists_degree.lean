-- Prove2me | solution 1 for GlobalTheory.KeyKa.KaHol.exists_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:41:28.76439+00:00
-- url     : https://prove2.me/submissions/e281d183-7849-4e0c-85d4-c48aaa9e10d6

import Mathlib
import Definitions.hex_75.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_LevBasis
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_12.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsIntegralOfIsAbelianSchemeField
import Definitions.hex_9d.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsLevBasisReal
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableOnCoordOfLinearIndependent
import Definitions.hex_2b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SimpleZerosMoveHolomorphically
import Definitions.hex_2e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnifValueJacZeros
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_51.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsDifferentiableOnTorsSq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_d9.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundlePowSectionsEqThetaLevelStatement
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicThetaOfLevelBasisStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKoszulTorsionTransversalSplitZerosStatement
import Definitions.hex_9d.hex_66.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosedStatement
import Definitions.hex_99.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrix
import Theorems.hex_1e.hex_b1.Thm_GlobalTheory_KeyKa_KaHol_IsLevel_mul
import Theorems.hex_37.hex_cd.Thm_GlobalTheory_KeyKa_KaHol_coords_iff
import Theorems.hex_71.hex_39.Thm_GlobalTheory_KeyKa_KaHol_isBasis_of_levB
import Theorems.hex_4e.hex_9e.Thm_GlobalTheory_KeyKa_KaHol_sub_step
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_dd.hex_77.Thm_GlobalTheory_KeyKa_KoszulCx_koszul_isCx
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_0e.hex_a0.Thm_GlobalTheory_KeyKa_torsSq_kosD_conj
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_d8.hex_ca.Thm_GlobalTheory_T_exists_koszulTorsion_transversal_split_zeros
import Theorems.hex_e3.hex_1e.Thm_GlobalTheory_T_exists_squareDeterminantComparison_isAlgClosed
import Theorems.hex_85.hex_d8.Thm_GlobalTheory_T_lineBundlePow_sections_eq_theta_level
import Theorems.hex_28.hex_8d.Thm_GlobalTheory_TorsionUnique_HasDeg_mul
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.KaHol
variable (x : KeyIn ℂ) (u : HolUnif x.P.A x.P.L x.P.g) {τ : Matrix (Fin x.P.g) (Fin x.P.g) ℂ} {a b : Fin x.P.g → ℂ}
  {n d : ℕ} {s : Fin x.P.g → RR x n} {F : Fin x.P.g → (Fin x.P.g → ℂ) → ℂ} {z : Fin d → Fin x.P.g → ℂ}
  {ch : Fin d → x.P.L.ι}
namespace GlobalTheory.KeyKa.KaHol
theorem _root_.solution (laws : Out.Laws) (hT : ThetaUnifAV) (hab : charHalf x.P.g a b) (hW : Wit x rfl u τ a b)
    {l : ℕ} (hn : 1 ≤ n) (hl : x.P.g * n < l) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ)
    (hal : ∀ m, (al m).transpose * al m = (m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    (hF : ∀ i, IsLevel τ a b n (F i) ∧ FnPw x u (s i) (F i)) (hE : EtZ x s (fun e => u.ex (z e)) ch)
    (Th : ∀ j, Fin ((l - j * n) ^ x.P.g) → (Fin x.P.g → ℂ) → ℂ) (hTh : ∀ j ≤ x.P.g, LevB τ a b (l - j * n) (Th j))
    (m) (hm : AnMul (N := fun j => (l - j * n) ^ x.P.g) F Th m) (lam : ℕ → ℂ)
    (hlam : ∀ j ≤ x.P.g, ∀ (bs : Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (la : ℂˣ),
      (∀ k, FnPw x u (bs k) (Th j k)) → IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) bs la → (la : ℂ) = lam j)
    (U : ℂˣ) (hU : (U : ℂ) = ∏ e, u.fr (ch e) (z e)) :
    ∃ (bs : ∀ j, Fin ((l - j * n) ^ x.P.g) → RR x (l - j * n)) (t : ℂˣ) (la : ℕ → ℂˣ),
      (∀ j ≤ x.P.g, IsBasis x (bs j) ∧ IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) (bs j) (la j)) ∧
      (∀ j ≤ x.P.g, (la j : ℂ) = lam j) ∧
      KosVal x l s (fun e => u.ex (z e)) ch bs (t * U ^ (2 * l) : ℂˣ) ∧
      TorsSq kdeg (kosD (N := fun j => (l - j * n) ^ x.P.g) m (evAn (N := fun j => (l - j * n) ^ x.P.g) Th z)) (t : ℂ) := by
  have h1 : ∀ j k, ∃ s : RR x (l - j * n), j ≤ x.P.g → FnPw x u s (Th j k) := by
    intro j k
    have hd := (GlobalTheory.T.lineBundlePow_sections_eq_theta_level hT _ x rfl u τ a b (l - j * n) hab hW).2
    by_cases hj : j ≤ x.P.g
    · obtain ⟨s, hs, -⟩ := hd _ ((hTh j hj).1 k)
      exact ⟨s, fun _ => hs⟩
    · obtain ⟨s, -⟩ := hd (fun _ => 0) ⟨differentiable_const _, fun _ _ _ => (mul_zero _).symm⟩
      exact ⟨s, fun h => absurd h hj⟩
  choose bs hbs using h1
  have hb : ∀ j ≤ x.P.g, IsBasis x (bs j) := fun j hj =>
    isBasis_of_levB x u hT rfl hab hW (hTh j hj) (bs j) fun k => hbs j k hj
  have h2 : ∀ j, ∃ la : ℂˣ, j ≤ x.P.g → IsSquareDeterminantComparison x (l - j * n) (al (l - j * n)) (bs j) la := by
    intro j
    by_cases hj : j ≤ x.P.g
    · have : j * n ≤ x.P.g * n := Nat.mul_le_mul_right _ hj
      obtain ⟨la, hla⟩ := GlobalTheory.T.exists_squareDeterminantComparison_isAlgClosed laws ℂ x (l - j * n) _ (bs j) (Nat.cast_ne_zero.2 (by omega)) (hal _) (hb j hj)
      exact ⟨la, fun _ => hla⟩
    · exact ⟨1, fun h => absurd h hj⟩
  choose la hla using h2
  obtain ⟨-, t₀, m₀, hm₀, ht₀⟩ := GlobalTheory.T.exists_koszulTorsion_transversal_split_zeros laws ℂ x n l d s bs _ ch hn hl hb hE
  have hcx := (KoszulCx.koszul_isCx ℂ x n l d s bs _ ch hl hb).2 m₀ hm₀ hE.1 hE.2.1
  have hfr : ∀ e, u.fr (ch e) (z e) ≠ 0 := fun e => u.fr_ne _ _ (hE.1 e)
  have hdet : (Matrix.diagonal fun e => u.fr (ch e) (z e) ^ l).det = (U : ℂ) ^ l := by
    rw [Matrix.det_diagonal, hU, Finset.prod_pow]
  obtain ⟨t, ht, htt⟩ := torsSq_kosD_conj ℂ x.P.g d (fun j => (l - j * n) ^ x.P.g) m₀ m _
    (evAn (N := fun j => (l - j * n) ^ x.P.g) Th z) (fun _ => 1)
    (Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal fun e => u.fr (ch e) (z e) ^ l)
      (hdet ▸ pow_ne_zero _ U.ne_zero)) t₀ (fun i j hj => by
      simp only [Units.val_one, Matrix.one_mul, Matrix.mul_one]
      ext k' k
      have hlev := IsLevel.mul (hF i).1 ((hTh (j + 1) hj).1 k) (sub_step hl hj)
      have e := (coords_iff x u (bs j) (Th j) (fun k => hbs j k hj.le) _ (fun z => F i z * Th (j + 1) k z)
        (fun c y hy => by
          rw [valAt'_mul]
          refine (congrArg₂ (· * ·) ((hF i).2 c y hy) (hbs (j + 1) k hj c y hy)).trans ?_
          rw [congrArg (u.fr c y ^ ·) (sub_step hl hj), pow_add]
          ring) _).1 (hm₀ i j hj k)
      exact congrFun (((hTh j hj.le).2 _ hlev).unique (hm i j hj k) e) k')
    (by
      ext e k
      simp only [Units.val_one, Matrix.mul_one]
      refine (Matrix.diagonal_mul _ _ _ _).trans ?_
      refine Eq.trans ?_ (hbs 0 k (Nat.zero_le _) (ch e) (z e) (hE.1 e)).symm
      simp [evAn, mul_comm]) hcx ht₀
  refine ⟨bs, t, la, fun j hj => ⟨hb j hj, hla j hj⟩,
    fun j hj => hlam j hj _ _ (fun k => hbs j k hj) (hla j hj), ⟨m₀, hm₀, ?_⟩, ht⟩
  have : t * U ^ (2 * l) = t₀ := by
    simp only [map_one, one_zpow, Finset.prod_const_one, _root_.mul_one] at htt
    rw [← htt, mul_comm 2 l, pow_mul]
    congr 2
    exact Units.ext hdet.symm
  rw [this]
  exact ht₀
end GlobalTheory.KeyKa.KaHol
