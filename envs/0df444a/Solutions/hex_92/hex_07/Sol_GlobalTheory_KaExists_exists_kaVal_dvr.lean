-- Prove2me | solution 1 for GlobalTheory.KaExists.exists_kaVal_dvr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:51:48.424674+00:00
-- url     : https://prove2.me/submissions/ac5275fe-11de-4bbd-abd5-4ff67f2052b2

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
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_91.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsAdmissibleKeyNumericalDataPrimeTo
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_95.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCompleteDiscreteValuationRingWithResidues
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantIndependentOfSectionsStatement
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_7d.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAlgClosedTransversalStatement
import Definitions.hex_a6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversallyStatement
import Definitions.hex_8c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KoszulInvariantLocallyHolomorphicPeriodMatrixStatement
import Definitions.hex_26.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtensionStatement
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_a7.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsSquareDetComparisonScaleSec
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_e2.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInNormalAt
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_ab.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalAtIffWit
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_3d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsIntegralKeyInvariantRuleCharZero
import Theorems.hex_2a.hex_01.Thm_GlobalTheory_KaExists_exists_coords
import Theorems.hex_28.hex_55.Thm_GlobalTheory_KaExists_exists_extension_algebraicIndependent
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_43.hex_8e.Thm_GlobalTheory_BoxSpan_exists_coords
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_6a.hex_f9.Thm_GlobalTheory_DiscrJacGlobal_main
import Theorems.hex_da.hex_b4.Thm_GlobalTheory_DiscrJacobian_der_tmul
import Theorems.hex_db.hex_2e.Thm_GlobalTheory_DiscrJacobian_mu_tmul
import Theorems.hex_6a.hex_94.Thm_GlobalTheory_DiscrJacobian_pairing_tmul
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_4e.hex_62.Thm_GlobalTheory_KaIndep_Framed_g_eq
import Theorems.hex_e9.hex_3f.Thm_GlobalTheory_KaIndep_exists_coords
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_KaLift_keyVia_cancel
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_68.hex_65.Thm_GlobalTheory_KeyGalDesc_exists_keyPB_pair
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_KeyGalDesc_g_eq
import Theorems.hex_ab.hex_fd.Thm_GlobalTheory_KeyGeneric_exists_coords
import Theorems.hex_6f.hex_93.Thm_GlobalTheory_KeyGeneric_keyVia_cancel
import Theorems.hex_12.hex_65.Thm_GlobalTheory_KeyLine_IsLinePt_g_eq
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_KeyLine_keyVia_cancel
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_1b.hex_c4.Thm_GlobalTheory_SimilUnit_IsVal_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8a.hex_fc.Thm_GlobalTheory_T_exists_keyInvariant_after_dvr_extension
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_T_generic_sections_meet_transversally
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_19.hex_64.Thm_GlobalTheory_exists_complete_discreteValuationRing_with_residues
import Theorems.hex_12.hex_b9.Thm_GlobalTheory_keyPB_trans
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.DiscrJacobian.der_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.mu_tmul
attribute [local simp] GlobalTheory.DiscrJacobian.pairing_tmul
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
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KaExists
open GlobalTheory.KeyGalDesc (g_eq exists_keyPB_pair)
namespace GlobalTheory.KaExists
theorem _root_.solution (hL : Out.Laws) (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (x : KeyIn R) {n l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ} (hA : admitted x.P.g n l l' al)
    (hM : IsUnit ((degProd x.P.g n l l' : ℕ) : R)) :
    ∃ (R' : Type) (_ : CommRing R') (_ : IsDomain R') (_ : IsDiscreteValuationRing R') (j : R →+* R')
      (x' : KeyIn R') (s' : Fin x'.P.g → RR x' n) (u : R'ˣ),
      Function.Injective j ∧ IsLocalHom j ∧ KeyPB x' x j ∧ KaVal x' n l l' al s' u := by
  classical
  let k := IsLocalRing.ResidueField R
  obtain ⟨Ω, _, _, _, T, hT⟩ := exists_extension_algebraicIndependent k (Fin x.P.g × Fin (n ^ x.P.g))
  let r : R →+* Ω := (algebraMap k Ω).comp (IsLocalRing.residue R)
  have hr : RingHom.ker r = IsLocalRing.maximalIdeal R := by
    rw [← IsLocalRing.ker_residue]
    exact RingHom.ker_comp_of_injective _ (algebraMap k Ω).injective
  obtain ⟨O, _, _, _, j, r', -, hj, hloc, hcomp, hker, hS⟩ :=
    exists_complete_discreteValuationRing_with_residues R Ω r (Finset.univ.image T) hr
  choose T' hT' using fun q => hS (T q) (Finset.mem_image_of_mem T (Finset.mem_univ q))
  obtain ⟨b, hb⟩ := (KeyBasis.main hL R x n (le_trans (by norm_num) hA.1)).1
  have pull : ∀ {S : Type} [CommRing S] (f : R →+* S), ∃ (y : KeyIn S) (φ : _) (w : _) (c : Fin (n ^ x.P.g) → RR y n),
      KeyVia y x f φ w ∧ ∀ i, SecVia y x φ w (c i) (b i) := fun f => by
    obtain ⟨y, hy⟩ := exists_keyPB_ring x f
    obtain ⟨φ, w, hv⟩ := (KeyVia.main _ _ x y _).1.1 hy
    choose t ht using fun s : RR x n => (((KeyVia.main _ _ x y _).2 φ w hv).1 n s).exists
    exact ⟨y, φ, w, fun i => t (b i), hv, fun i => ht _⟩
  obtain ⟨xk, φk, wk, bk, hvk, hbk⟩ := pull (IsLocalRing.residue R)
  obtain ⟨xO, φO, wO, bO, hvO, hbO⟩ := pull j
  obtain ⟨xΩ, φΩ, wΩ, bΩ, hvΩ, hbΩ⟩ := pull r
  have pk := (KeyVia.main _ _ x xk _).1.2 ⟨_, _, hvk⟩
  have pO := (KeyVia.main _ _ x xO _).1.2 ⟨_, _, hvO⟩
  have gk := g_eq pk
  have gO := g_eq pO
  have gΩ := g_eq ((KeyVia.main _ _ x xΩ _).1.2 ⟨_, _, hvΩ⟩)
  obtain ⟨φ₁, w₁, hv₁, -, hs₁⟩ := KaLift.keyVia_cancel (f' := algebraMap k Ω) hvk hvΩ
  obtain ⟨φ₂, w₂, hv₂, -, hs₂⟩ := KaLift.keyVia_cancel (f' := r') hvO (hcomp ▸ hvΩ)
  have hbk' := (KeyBasis.main hL R x n (le_trans (by norm_num) hA.1)).2 b hb _ _ xk φk wk bk hvk hbk
  choose s hs using fun i : Fin xO.P.g => exists_coords xO bO (fun q => T' (i.cast gO, q))
  choose t ht using fun s : RR xO n => (((KeyVia.main _ _ xO xΩ _).2 φ₂ w₂ hv₂).1 n s).exists
  have g₂ : xΩ.P.g = xO.P.g := gΩ.trans gO.symm
  have hc : ∀ i : Fin xΩ.P.g, Coords xΩ bΩ (fun q => T (i.cast gΩ, q)) (t (s (i.cast g₂))).f := fun i => by
    have := ((KeyVia.main _ _ xO xΩ _).2 φ₂ w₂ hv₂).2.2 n _ bO bΩ _ _ _
      (fun q => hs₂ n _ _ _ (hbO q) (hbΩ q)) (ht (s (i.cast g₂))) (hs _)
    simpa only [hT', Fin.cast_cast] using this
  have gen : ∀ {m : ℕ} (e : xk.P.g = m) (bk : Fin (n ^ m) → RR xk n) (bΩ : Fin (n ^ m) → RR xΩ n)
      (T : Fin xΩ.P.g × Fin (n ^ m) → Ω) (s : Fin xΩ.P.g → RR xΩ n), IsBasis xk bk →
      (∀ q, SecVia xΩ xk φ₁ w₁ (bΩ q) (bk q)) → AlgebraicIndependent k T →
      (∀ i, Coords xΩ bΩ (fun q => T (i, q)) (s i).f) → ∃ (d : ℕ) (z : Fin d → Pt xΩ) (ch : Fin d → xΩ.P.L.ι),
        EtZ xΩ s z ch := fun e bk bΩ T s h₁ h₂ h₃ h₄ => by
    subst e
    exact GlobalTheory.T.generic_sections_meet_transversally hL k Ω xk xΩ φ₁ w₁ n bk bΩ T s hA.1 hv₁ h₁ h₂ h₃ h₄
  obtain ⟨d, z, ch, hz⟩ := gen gk bk bΩ (T ∘ Prod.map (Fin.cast gΩ) id) (fun i => t (s (i.cast g₂))) hbk'
    (fun q => hs₁ n _ _ _ (hbk q) (hbΩ q))
    (hT.comp _ ((Fin.cast_injective gΩ).prodMap Function.injective_id)) hc
  obtain ⟨O', _, _, _, j', -, x', φ', w', -, s', u, hj', hloc', -, hv', -, hu⟩ :=
    GlobalTheory.T.exists_keyInvariant_after_dvr_extension hL O Ω r' xO xΩ φ₂ w₂ n l l' al d g₂ s _ z ch hker (gO ▸ hA)
      (by rw [gO]; simpa using hM.map j) hv₂ (fun i => ht _) hz
  exact ⟨O', inferInstance, inferInstance, inferInstance, j'.comp j, x', s', u, hj'.comp hj, inferInstance,
    keyPB_trans _ _ _ x xO x' _ _ pO ((KeyVia.main _ _ xO x' _).1.2 ⟨_, _, hv'⟩), hu⟩
end GlobalTheory.KaExists
