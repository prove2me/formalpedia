-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.EigBase.isIntegrallyClosed_of_snc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:39:42.375617+00:00
-- url     : https://prove2.me/submissions/a0427aa8-6dcd-43ca-bbb4-7d06811e8b3a

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_38.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericCoordsDescendSubfield
import Definitions.hex_4f.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsOfGenericPointStatement
import Definitions.hex_64.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagModelCommonRefinementStatement
import Definitions.hex_71.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelReindexedCoordsStatement
import Definitions.hex_3e.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexCoordsReindexedStatement
import Definitions.hex_f6.hex_94.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGenericIsGenericPointStatement
import Definitions.hex_a1.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointFactorsOpenStatement
import Definitions.hex_6e.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeConstantRankStatement
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeClosureStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_f7.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDomainAndIsIntegrallyClosedAtPrimeOfSmoothOfCo
import Definitions.hex_f8.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueAct
import Definitions.hex_f5.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCoordsForComponent
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_a4.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_SatModel_unitAt_int
import Theorems.hex_a1.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_regAt_isLocalRing_isFractionRing_stalk
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization
import Theorems.hex_96.hex_56.Thm_GlobalTheory_isDomain_and_isIntegrallyClosed_atPrime_of_smooth
import Theorems.hex_25.hex_3a.Thm_GlobalTheory_isIntegrallyClosed_of_smooth
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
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
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.EigBase
namespace GlobalTheory.CompanionTheory.Ar.EigBase
theorem _root_.solution {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
    [CharZero Ω] {X : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ X} {y : (Σ k, J k) → Ω} {e : ℕ}
    {bd : Ideal (MRing J)} (htie : CoordTie ℤ ξ fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)
    (hsnc : Cmp.IsSncModel y e bd) (q : Cpt ξ) (hq : ∀ r : ℕ, r.Prime → ¬ InFibre ξ r q) :
    IsIntegrallyClosed (regAt ξ q) := by
  classical
  have hg := htie.gen
  obtain ⟨hloc, hfr, -⟩ := regAt_isLocalRing_isFractionRing_stalk X Ω ξ hg q
  obtain ⟨c, hc0, hc⟩ := htie.cover q
  have hck : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => (Finset.prod_ne_zero_iff.1 hc0) k (Finset.mem_univ k)
  let r : (Σ k, J k) → Ω := fun p => y p / y ⟨p.1, c p.1⟩
  have hseg : ∀ c' : (k : K) → J k, (∏ k, y ⟨k, c' k⟩) / (∏ k, y ⟨k, c k⟩) = ∏ k, r ⟨k, c' k⟩ := fun c' =>
    (Finset.prod_div_distrib _ _).symm
  have hr : ∀ p, r p ∈ regAt ξ q := by
    rintro ⟨k, i⟩
    have h := hc (Function.update c k i)
    have e : ∏ k', r ⟨k', Function.update c k i k'⟩ = r ⟨k, i⟩ := by
      rw [Finset.prod_eq_single k]
      · simp
      · intro b _ hb
        rw [Function.update_of_ne hb]
        exact div_self (hck b)
      · simp
    rw [← e, ← hseg]
    exact h
  have hQ : ∀ a : ℚ, algebraMap ℚ Ω a ∈ regAt ξ q := by
    intro a
    have hd : ((a.den : ℤ) : Ω) ≠ 0 := by exact_mod_cast a.den_nz
    have hu := SatModel.unitAt_int hq hd
    have e : algebraMap ℚ Ω a = (a.num : Ω) * ((a.den : ℤ) : Ω)⁻¹ := by
      rw [eq_ratCast, Rat.cast_def]
      simp [div_eq_mul_inv]
    rw [e]
    exact mul_mem (intCast_mem _ _) hu.2.2
  let A : Subalgebra ℚ Ω :=
    { carrier := regAt ξ q
      mul_mem' := fun ha hb => mul_mem ha hb
      one_mem' := one_mem _
      add_mem' := fun ha hb => add_mem ha hb
      zero_mem' := zero_mem _
      algebraMap_mem' := hQ }
  have hR : Algebra.adjoin ℚ (Set.range r) ≤ A := Algebra.adjoin_le (by rintro _ ⟨p, rfl⟩; exact hr p)
  obtain ⟨m, f, a, hf, ha, hs1, hsm⟩ := hsnc c hck
  let f' : Fin m → regAt ξ q := fun l => ⟨f l, hR (hf l)⟩
  let a' : Fin m → regAt ξ q := fun l => ⟨a l, hR (ha l)⟩
  have hsum' : ∑ l, a' l * f' l = 1 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact hs1
  obtain ⟨l, hl⟩ : ∃ l, IsUnit (f' l) := by
    by_contra hcon
    push_neg at hcon
    have h1 : (1 : regAt ξ q) ∈ IsLocalRing.maximalIdeal (regAt ξ q) := by
      rw [← hsum']
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).2 (hcon l))
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top h1
  obtain ⟨u, hu⟩ := hl.exists_right_inv
  have hu' : f l * (u : Ω) = 1 := congrArg Subtype.val hu
  have hfl0 : f l ≠ 0 := left_ne_zero_of_mul_eq_one hu'
  have hfinv : (f l)⁻¹ ∈ regAt ξ q := by
    rw [← eq_inv_of_mul_eq_one_right hu']
    exact u.2
  let S : Subalgebra ℚ Ω := Algebra.adjoin ℚ (insert (f l)⁻¹ (Set.range r))
  obtain ⟨hsmooth, -⟩ := hsm l hfl0 S rfl
  haveI := hsmooth
  haveI : IsIntegrallyClosed S := GlobalTheory.isIntegrallyClosed_of_smooth ℚ S
  have hSle : S ≤ A := Algebra.adjoin_le (by
    rintro _ (rfl | ⟨p, rfl⟩)
    · exact hfinv
    · exact hr p)
  have hZ : ∀ s ∈ Algebra.adjoin ℤ (Set.range fun c' : (k : K) → J k =>
      (∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩), s ∈ S := by
    have h : Algebra.adjoin ℤ (Set.range fun c' : (k : K) → J k => (∏ k, y ⟨k, c' k⟩) / ∏ k, y ⟨k, c k⟩) ≤
        S.restrictScalars ℤ := Algebra.adjoin_le (by
      rintro _ ⟨c', rfl⟩
      show _ ∈ S
      simp only [hseg]
      exact Subalgebra.prod_mem _ fun k _ => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨_, rfl⟩))
    exact fun s hs => h hs
  let φ : S →+* regAt ξ q :=
    { toFun := fun s => ⟨s.1, hSle s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra S (regAt ξ q) := φ.toAlgebra
  let P : Ideal S := (IsLocalRing.maximalIdeal (regAt ξ q)).comap (algebraMap S (regAt ξ q))
  haveI : P.IsPrime := Ideal.comap_isPrime _ _
  have hP : ∀ s : S, s ∉ P ↔ IsUnit (algebraMap S (regAt ξ q) s) := fun s => IsLocalRing.notMem_maximalIdeal
  haveI : IsLocalization.AtPrime (regAt ξ q) P :=
    { map_units := fun s => (hP s).1 s.2
      surj := fun z => by
        obtain ⟨s, hs, hsu, hsa⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ _ _ htie c q ⟨hc0, hc⟩ z.1).1 z.2
        have hsu' : IsUnit (algebraMap S (regAt ξ q) ⟨s, hZ s hs⟩) := by
          refine IsUnit.of_mul_eq_one (⟨s⁻¹, hsu.2.2⟩ : regAt ξ q) (Subtype.ext ?_)
          exact mul_inv_cancel₀ hsu.1
        refine ⟨(⟨s * z.1, hZ _ hsa⟩, ⟨⟨s, hZ s hs⟩, (hP _).2 hsu'⟩), Subtype.ext ?_⟩
        exact mul_comm _ _
      exists_of_eq := fun {a b} h => ⟨1, by
        have : a = b := Subtype.ext (show (a : Ω) = b from congrArg (Subtype.val : regAt ξ q → Ω) h)
        rw [this]⟩ }
  exact (GlobalTheory.isDomain_and_isIntegrallyClosed_atPrime_of_smooth ℚ P (regAt ξ q)).2
end GlobalTheory.CompanionTheory.Ar.EigBase
