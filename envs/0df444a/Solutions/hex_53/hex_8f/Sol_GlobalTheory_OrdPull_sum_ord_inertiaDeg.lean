-- Prove2me | solution 1 for GlobalTheory.OrdPull.sum_ord_inertiaDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:06:21.578207+00:00
-- url     : https://prove2.me/submissions/f5430abe-f7f9-4e07-a02b-020b1772b1d6

import Mathlib
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
import Definitions.hex_d7.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericallyFiniteFiniteNearCodimOnePointStatement
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrdMulInertiaDegEqFinrankMulOrdStatement
import Definitions.hex_1c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeEqInertiaDegAffineChartStatement
import Definitions.hex_53.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertiaDegBotEqFinrankFiniteDomainStatement
import Definitions.hex_51.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSchemeOrdPullbackResidueDegreeCodimOne
import Theorems.hex_1b.hex_d7.Thm_GlobalTheory_OrdPull_ord_isLocalization
import Theorems.hex_fe.hex_be.Thm_GlobalTheory_OrdPull_inertiaDeg_isLocalization
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_HermTools_IsExtension_finrank_eq
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_6d.hex_d5.Thm_GlobalTheory_IsQuasiRegularSeq_of_isLocalization
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_89.hex_83.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_finrank_eq
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SchemeWords_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_ShortVectors_finrank_eq
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq
import Theorems.hex_0e.hex_6e.Thm_P2M_GlobalTheory_T_finsum_ord_mul_inertiaDeg_eq_finrank_mul_ord__1fcb71323d4a
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt
open GlobalTheory GlobalTheory.OrdPull
namespace GlobalTheory.OrdPull
theorem _root_.solution (R S : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [CommRing S] [IsDomain S]
    [Algebra R S] [Module.Finite R S] (hi : Function.Injective (algebraMap R S)) (p : Ideal R) [p.IsPrime]
    (hp : p.height = 1) (a : R) (ha : a ≠ 0) :
    ∑ᶠ q ∈ {q : PrimeSpectrum S | q.asIdeal.comap (algebraMap R S) = p},
      ((Ring.ord (Localization.AtPrime q.asIdeal) (algebraMap S _ (algebraMap R S a))).toNat : ℤ) *
        (q.asIdeal.inertiaDeg R : ℤ) =
      (Module.finrank R S : ℤ) * ((Ring.ord (Localization.AtPrime p) (algebraMap R _ a)).toNat : ℤ) := by
  let A := Localization.AtPrime p
  let M := Algebra.algebraMapSubmonoid S p.primeCompl
  let B := Localization M
  have hM : M ≤ nonZeroDivisors S := by
    rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ hi).2 fun h => hr (h ▸ p.zero_mem))
  haveI : IsDomain B := IsLocalization.isDomain_localization hM
  haveI : Module.Finite A B := Module.Finite.of_isLocalization R S p.primeCompl
  have hiAB : Function.Injective (algebraMap A B) := localizationAlgebra_injective A B hi
  have hd : ringKrullDim A = 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height p A, hp]; rfl
  have haA : algebraMap R A a ≠ 0 :=
    (map_ne_zero_iff _ (IsLocalization.injective A p.primeCompl_le_nonZeroDivisors)).2 ha
  have hr : Module.finrank A B = Module.finrank R S := by
    rw [IsLocalization.finrank_eq A p.primeCompl p.primeCompl_le_nonZeroDivisors]
    exact IsLocalizedModule.finrank_eq p.primeCompl (IsScalarTower.toAlgHom R S B).toLinearMap
      p.primeCompl_le_nonZeroDivisors
  rw [← hr, ← GlobalTheory.T.finsum_ord_mul_inertiaDeg_eq_finrank_mul_ord' A B hiAB hd _ haA]
  have hc : ∀ Q : Ideal B, (Q.comap (algebraMap S B)).comap (algebraMap R S) =
      (Q.comap (algebraMap A B)).comap (algebraMap R A) := fun Q => by
    rw [Ideal.comap_comap, Ideal.comap_comap, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
  symm
  refine finsum_mem_eq_of_bijOn (PrimeSpectrum.comap (algebraMap S B)) ⟨?_, ?_, ?_⟩ ?_
  · intro Q hQ
    change (Q.asIdeal.comap (algebraMap S B)).comap (algebraMap R S) = p
    rw [hc, show Q.asIdeal.comap (algebraMap A B) = _ from hQ]
    exact Localization.AtPrime.under_maximalIdeal
  · exact (PrimeSpectrum.localization_comap_injective B M).injOn
  · intro q hq
    have hq' : q.asIdeal.comap (algebraMap R S) = p := hq
    have : q ∈ Set.range (PrimeSpectrum.comap (algebraMap S B)) := by
      rw [PrimeSpectrum.localization_comap_range B M]
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨r, hr, rfl⟩ h
      exact hr (hq' ▸ h)
    obtain ⟨Q, rfl⟩ := this
    refine ⟨Q, ?_, rfl⟩
    change Q.asIdeal.comap (algebraMap A B) = _
    refine (IsLocalization.orderEmbedding p.primeCompl A).injective ?_
    exact (hc _).symm.trans (hq'.trans Localization.AtPrime.under_maximalIdeal.symm)
  · intro Q hQ
    haveI : IsLocalization.AtPrime (Localization.AtPrime Q.asIdeal) (Q.asIdeal.under S) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization M _ Q.asIdeal
    have e1 := ord_isLocalization (Q.asIdeal.under S) (Localization.AtPrime Q.asIdeal) (algebraMap R S a)
    have e2 : algebraMap B (Localization.AtPrime Q.asIdeal) (algebraMap A B (algebraMap R A a)) =
        algebraMap S _ (algebraMap R S a) := by
      rw [← IsScalarTower.algebraMap_apply R A B, IsScalarTower.algebraMap_apply R S B,
        ← IsScalarTower.algebraMap_apply S B]
    have e3 := Ideal.inertiaDeg_tower (R := R) (Q.asIdeal.under S) Q.asIdeal
    have e4 := Ideal.inertiaDeg_tower (R := R) (Q.asIdeal.under A) Q.asIdeal
    rw [inertiaDeg_isLocalization M B, mul_one] at e3
    rw [inertiaDeg_isLocalization p.primeCompl A, one_mul] at e4
    rw [e2, e1, ← e4, e3]
    rfl
end GlobalTheory.OrdPull
