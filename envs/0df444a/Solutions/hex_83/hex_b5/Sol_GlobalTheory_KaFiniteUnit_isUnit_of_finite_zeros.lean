-- Prove2me | solution 1 for GlobalTheory.KaFiniteUnit.isUnit_of_finite_zeros
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:51:27.234486+00:00
-- url     : https://prove2.me/submissions/ffb17806-cc73-41bb-9e94-4903dfab18a9

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TorsSqMap
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChangeStatement
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsL2ValFieldOrDvrSplitKernelStatement
import Definitions.hex_3a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitudeStatement
import Definitions.hex_94.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DiscriminantEqJacobianCompleteIntersectionDvrStatement
import Definitions.hex_47.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZeros
import Theorems.hex_83.hex_65.Thm_GlobalTheory_KaFiniteUnit_exists_points_extension
import Theorems.hex_2b.hex_31.Thm_GlobalTheory_KaFiniteUnit_finite_preimage_fibre
import Theorems.hex_26.hex_83.Thm_GlobalTheory_KaFiniteUnit_keyVia_trans
import Theorems.hex_0c.hex_23.Thm_GlobalTheory_KaFiniteUnit_exists_pull_hom
import Theorems.hex_e3.hex_4c.Thm_GlobalTheory_KaFiniteUnit_etZ_pull
import Theorems.hex_43.hex_14.Thm_GlobalTheory_KaFiniteUnit_exists_unit_kaVal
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
import Theorems.hex_a2.hex_28.Thm_GlobalTheory_KaLift_keyVia_cancel
import Theorems.hex_9a.hex_fa.Thm_GlobalTheory_KeyBasis_main
import Theorems.hex_40.hex_07.Thm_GlobalTheory_KeyKa_EtBaseChange_mem_nonzeroLocus_via
import Theorems.hex_29.hex_77.Thm_GlobalTheory_KeyPow_keyIn_baseChange
import Theorems.hex_25.hex_97.Thm_GlobalTheory_KeyRow_main
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_KeyVia_main
import Theorems.hex_8a.hex_08.Thm_GlobalTheory_KosResidueExact_main
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_4b.hex_86.Thm_GlobalTheory_RelBasisFibre_main
import Theorems.hex_5e.hex_86.Thm_GlobalTheory_SectionsProduct_main
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_1f.hex_75.Thm_GlobalTheory_T_keyInvariantFromIntersection_unique
import Theorems.hex_76.hex_93.Thm_GlobalTheory_T_keyInvariant_baseChange
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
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



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaFiniteUnit
namespace GlobalTheory.KaFiniteUnit
theorem _root_.solution : Out.Laws → ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℚ O] (F : Type) [Field F] (f : O →+* F) (x : KeyIn O) (xF : KeyIn F) φ w (n l l' : ℕ) (al : ℕ → Matrix (Fin 4) (Fin 4) ℤ) (hg : xF.P.g = x.P.g) (s : Fin x.P.g → RR x n) (sF : Fin xF.P.g → RR xF n) (κ : Fˣ) (a : O) (e : ℤ), Function.Injective f → admitted x.P.g n l l' al → KeyVia xF x f φ w → (∀ i, SecVia xF x φ w (sF i) (s (i.cast hg))) → {y : x.P.A.left | x.P.A.hom y = IsLocalRing.closedPoint O ∧ ∀ i, y ∉ Out.nonzeroLocus (s i)}.Finite → KaVal xF n l l' al sF κ → (κ : F) ^ e = f a → e ≠ 0 → IsUnit a := by
  intro laws O _ _ _ _ F _ f x xF φ w n l l' al hg s sF κ a e hf hadm hx hs hfin hκ ha _
  have hκ' := hκ
  obtain ⟨z, ch, b, b₂, -, -, -, lam, lam₂, E, -, hb, hb₂, -⟩ := hκ'
  have h₀ : ∀ k j : ℕ, ∃ S : Set (Pt xF), S.Finite ∧ (k = l ∨ k = l' → j ≤ xF.P.g →
      ∃ ξ : (Fin 4 → Fin ((k - j * n) ^ xF.P.g)) → Fin 4 → Pt xF, (∀ I r, ξ I r ∈ S) ∧
        Function.Injective ξ ∧ ∀ I c, (List.ofFn fun r : Fin 4 => ξ I r ^ al (k - j * n) r c).prod = 1) := fun k j => by
    by_cases h : (k = l ∨ k = l') ∧ j ≤ xF.P.g
    · obtain ⟨c, la, ξ, -, -, -, -, h₁, h₂, -⟩ : ∃ c la, IsSquareDeterminantComparison xF (k - j * n) (al (k - j * n)) c la := by
        rcases h.1 with rfl | rfl
        exacts [⟨_, _, (hb j h.2).2⟩, ⟨_, _, (hb₂ j h.2).2⟩]
      refine ⟨Set.range fun p : _ × _ => ξ p.1 p.2, Set.finite_range _, fun _ _ => ⟨ξ, fun I r => ⟨(I, r), rfl⟩,
        fun I I' hI => ?_, h₂⟩⟩
      by_contra hne
      obtain ⟨r, hr⟩ := h₁ I I' hne (IsLocalRing.closedPoint F)
      exact hr (by rw [hI])
    · exact ⟨∅, Set.finite_empty, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ h⟩
  choose S hS hS' using h₀
  let A : Set (Pt xF) := Set.range z ∪ ⋃ j ∈ Set.Iic xF.P.g, (S l j ∪ S l' j)
  haveI : Finite A := ((Set.finite_range z).union
    ((Set.finite_Iic _).biUnion fun j _ => (hS l j).union (hS l' j))).to_subtype
  haveI := x.P.isAb.proper
  have hp : IsPullback φ xF.P.A.hom x.P.A.hom (spMap f) := hx.choose_spec.choose_spec.choose_spec.1.1
  obtain ⟨O', _, _, _, _, j, Ω, _, i, g, hj, hgi, hsq, hq⟩ := exists_points_extension f hf x.P.A.hom
    (fun p : A => p.1.left ≫ φ) (fun p => by
      rw [Category.assoc, hp.w, ← Category.assoc, Over.w]
      exact Category.id_comp _)
  obtain ⟨x', hx'⟩ := KeyPow.keyIn_baseChange laws.polBaseChange O O' x j
  obtain ⟨φ', w', H'⟩ := (KeyVia.main _ _ x x' j).1.1 hx'
  have hg' : x'.P.g = x.P.g := H'.choose_spec.choose
  have hp' : IsPullback φ' x'.P.A.hom x.P.A.hom (spMap j) := H'.choose_spec.choose_spec.choose_spec.1.1
  choose s' hs' using fun i : Fin x'.P.g => (((KeyVia.main _ _ x x' j).2 φ' w' H').1 n (s (i.cast hg'))).exists
  obtain ⟨y, hy⟩ := KeyPow.keyIn_baseChange laws.polBaseChange F Ω xF i
  obtain ⟨ψ, v, H₁⟩ := (KeyVia.main _ _ xF y i).1.1 hy
  have hg₁ : y.P.g = xF.P.g := H₁.choose_spec.choose
  choose s₁ hs₁ using fun a : Fin y.P.g => (((KeyVia.main _ _ xF y i).2 ψ v H₁).1 n (sF (a.cast hg₁))).exists
  obtain ⟨v₂, H₂, sec₂⟩ := keyVia_trans hx H₁
  obtain ⟨χ, v₃, H₃, hχ, sec₃⟩ := KaLift.keyVia_cancel (f' := g) H' (hsq.symm ▸ H₂)
  have hg₃ : y.P.g = x'.P.g := (hg₁.trans hg).trans hg'.symm
  obtain ⟨u₁, hu₁, hu₁'⟩ := exists_pull_hom H₁ i.injective
  obtain ⟨u₃, hu₃, hu₃'⟩ := exists_pull_hom H₃ hgi
  have hA : ∀ p ∈ A, ∃ q, u₃ q = u₁ p := fun p hpA => by
    obtain ⟨q, e₁, e₂⟩ := hq ⟨p, hpA⟩
    have hw : q ≫ x.P.A.hom = 𝟙 _ ≫ spMap j := e₁.trans (Category.id_comp _).symm
    let q' : Pt x' := Over.homMk (hp'.lift q (𝟙 _) hw) (hp'.lift_snd _ _ _)
    have e₃ : q'.left ≫ φ' = q := hp'.lift_fst _ _ _
    have e₄ : q'.left ≫ x'.P.A.hom = 𝟙 _ := Over.w _
    have e₅ : (u₁ p).left ≫ y.P.A.hom = 𝟙 _ := Over.w _
    have hp₃ : IsPullback χ y.P.A.hom x'.P.A.hom (spMap g) := H₃.choose_spec.choose_spec.choose_spec.1.1
    refine ⟨q', ((hu₃' q' _).2 (hp'.hom_ext ?_ ?_)).symm⟩
    · rw [Category.assoc, Category.assoc, hχ, e₃, e₂, ← Category.assoc, (hu₁' p _).1 rfl, Category.assoc]
    · rw [Category.assoc, Category.assoc, e₄, hp₃.w, ← Category.assoc, e₅]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  choose z' hz' using fun a => hA (z a) (Or.inl ⟨a, rfl⟩)
  obtain ⟨ch₁, E₁⟩ := etZ_pull hg₁ H₁ hs₁ (z' := fun a => u₁ (z a)) (fun a => (hu₁' _ _).1 rfl) E
  have hO : ∀ m : ℕ, 1 ≤ m → IsUnit (m : O') := fun m hm => by
    have := (isUnit_iff_ne_zero.2 (by exact_mod_cast (by omega : m ≠ 0) : (m : ℚ) ≠ 0)).map (j.comp (algebraMap ℚ O))
    rwa [map_natCast] at this
  haveI : CharZero Ω := (RingHom.charZero_iff ((i.comp f).comp (algebraMap ℚ O)).injective).1 inferInstance
  obtain ⟨u, hu⟩ : ∃ u : O'ˣ, KaVal y n l l' al s₁ (Units.map g.toMonoidHom u) := by
    refine exists_unit_kaVal laws hg₃ (s := s') (s' := s₁) (by rw [hg₁]) z' hO hgi (hg'.symm ▸ hadm) H₃
      (fun a => sec₃ n _ _ _ (hs' (a.cast hg₃)) (sec₂ n _ _ _ (hs (a.cast hg₁)) (hs₁ a))) ?_ E₁
      (fun a => (hu₃' _ _).1 (hz' a).symm) ?_
    · have hcl : IsClosed {t : x.P.A.left | x.P.A.hom t = IsLocalRing.closedPoint O ∧ ∀ a, t ∉ Out.nonzeroLocus (s a)} := by
        refine IsClosed.inter ((IsLocalRing.isClosed_singleton_closedPoint O).preimage x.P.A.hom.continuous) ?_
        change IsClosed {t : x.P.A.left | ∀ a, t ∉ Out.nonzeroLocus (s a)}
        rw [Set.setOf_forall]
        exact isClosed_iInter fun a => (Out.nonzeroLocus (s a)).isOpen.isClosed_compl
      refine (finite_preimage_fibre hp' hcl hfin (IsLocalRing.closedPoint O')).subset fun t ht => ⟨ht.1, ?_, fun a h => ?_⟩
      · exact (congrArg (fun q => q t) hp'.w).trans ((congrArg (spMap j) ht.1).trans (IsLocalRing.comap_closedPoint j))
      · exact ht.2 (a.cast hg'.symm) (EtBaseChange.mem_nonzeroLocus_via (hs' (a.cast hg'.symm)) t h)
    · intro k hk c hc
      rw [hg'.trans hg.symm] at hc ⊢
      obtain ⟨ξ, h₁, h₂, h₃⟩ := hS' k c hk hc
      choose ξ' hξ' using fun I r => hA (ξ I r) (Or.inr (Set.mem_biUnion hc (by
        rcases hk with rfl | rfl
        exacts [Or.inl (h₁ I r), Or.inr (h₁ I r)])))
      refine ⟨ξ', fun I I' h => h₂ (funext fun r => hu₁ ?_), fun I r => hu₃ ?_⟩
      · rw [← hξ', ← hξ', h]
      · have := congrArg u₁ (h₃ I r)
        simp only [map_list_prod, List.map_ofFn, Function.comp_def, map_zpow, map_one, hξ'] at this ⊢
        exact this
  have h₁ := T.keyInvariant_baseChange laws F Ω xF y i ψ v n l l' al hg₁ sF s₁ κ (hg.symm ▸ hadm) H₁ hs₁ hκ
  have h₂ : i κ = g u := congrArg Units.val
    (T.keyInvariantFromIntersection_unique laws Ω y n l l' al s₁ _ _ ((hg₁.trans hg).symm ▸ hadm) h₁ hu)
  have h₃ : g (j a) = g (u ^ e : O'ˣ) := by
    refine (RingHom.congr_fun hsq a).trans ?_
    rw [RingHom.comp_apply, ← ha, map_zpow₀, h₂]
    exact ((congrArg Units.val (map_zpow (Units.map g.toMonoidHom) u e)).trans (Units.val_zpow_eq_zpow_val _ _)).symm
  exact (isUnit_map_iff j a).1 (hgi h₃ ▸ Units.isUnit _)
end GlobalTheory.KaFiniteUnit
