-- Prove2me | solution 1 for UpperTheory.Ru.crystallineComparison.congBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:59.497983+00:00
-- url     : https://prove2.me/submissions/26155f4b-415b-4b07-8e26-c695aa69c169

import Definitions.hex_cf.hex_4b.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CrysCopy
import Definitions.hex_bb.hex_0a.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_FlatOfDvr
import Definitions.hex_2a.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_BcCover
import Definitions.hex_a5.hex_fb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_IntMap
import Definitions.hex_41.hex_7f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_OkDvr
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_f4.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FKEqResDeg
import Definitions.hex_32.hex_92.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EtaleCohomology_CardResOK
import Theorems.hex_06.hex_e2.Thm_CrystallineSemistableComparison_Pb_Kap_ok_dvr_pf
import Theorems.hex_14.hex_7b.Thm_Formalism_DV_GaussP_maximalIdeal_eq
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_20.hex_0c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Op_maximalIdeal_eq
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_8c.hex_6b.Thm_GlobalTheory_AinfK_fK_eq_resDeg
import Theorems.hex_9e.hex_b3.Thm_GlobalTheory_BKReal_Fq_pow_card
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_3d.hex_b5.Thm_GlobalTheory_Ex_OneLevel_dvd_pow_sub
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_f5.Thm_GlobalTheory_MemLoc_TPhi_log_pow
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5a.hex_d7.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
import Theorems.hex_e4.hex_06.Thm_UpperTheory_Gal_Seam_bcCover
import Theorems.hex_fb.hex_3f.Thm_UpperTheory_Gal_Seam_intMap
import Theorems.hex_2d.hex_03.Thm_UpperTheory_Ru_crystallineComparison_ptIdBC
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.Pst TensorProduct Module Matrix CrystallineSemistableComparison
open GlobalTheory.GalV (HTower)
namespace UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.Int.Geo UpperTheory.Gal.Seam
private theorem card_res_OK {l : ℕ} [Fact l.Prime] (K : FinExt l) [IsLocalRing ↥(OK l K.1)] :
    Nat.card (IsLocalRing.ResidueField ↥(OK l K.1)) = l ^ GlobalTheory.AinfK.fK K := by
  rw [← GlobalTheory.AinfK.card_res K]
  exact (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv (okEquiv K)).toEquiv).symm
private theorem dvd_pow_sub {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {q : ℕ} (hq : q ≠ 0)
    (hc : Nat.card (IsLocalRing.ResidueField R) = q) {t : R} (ht : Irreducible t) (x : R) : t ∣ x ^ q - x := by
  have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rwa [hc])
  letI := Fintype.ofFinite (IsLocalRing.ResidueField R)
  have h := FiniteField.pow_card (IsLocalRing.residue R x)
  rw [← Nat.card_eq_fintype_card, hc] at h
  rw [← Ideal.mem_span_singleton, ← ht.maximalIdeal_eq, ← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, h, sub_self]
end UpperTheory.Ru.crystallineComparison
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.Int.Geo UpperTheory.Gal.Seam UpperTheory.Ru.crystallineComparison
end
end

set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.Pst TensorProduct Module Matrix CrystallineSemistableComparison
open GlobalTheory.GalV (HTower)
open UpperTheory.Gal.crystallineComparison UpperTheory.Gal.Int.Geo UpperTheory.Gal.Seam UpperTheory.Ru.crystallineComparison
namespace UpperTheory.Ru.crystallineComparison
theorem _root_.solution :
    UpperTheory.Ru.crystallineComparison.CongBC := by
  intro E Ω _ _ _ _ _ l _ L _ H θ w hl n ϑ hC A hA O _ _ _ Bw hB
  obtain ⟨C, p, f, hp, hpw, hN, hO, ϖ, T, γ, m, hϖ, hid, hT⟩ := hC
  have epl : p = l := by
    by_contra hne
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp Fact.out).2 hne)
    have h1 : (1 : 𝓞 E) ∈ w.asIdeal := by
      have h := congrArg (Int.cast : ℤ → 𝓞 E) hab
      push_cast at h
      rw [← h]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpw) (Ideal.mul_mem_left _ _ hl)
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  subst epl
  have hNv : normV w = p ^ f := by
    rw [← hN, Ideal.absNorm_apply, Submodule.cardQuot_apply]; rfl
  have hf : resDeg p w = f := by
    rw [resDeg, hNv, Nat.log_pow hp.one_lt]
  subst hf
  have hpos : 0 < resDeg p w := Nat.pos_of_ne_zero fun h0 =>
    w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 (by rw [hN, h0, pow_zero]))
  haveI := Bw.Kw.2
  obtain ⟨hD, hV, -⟩ := CrystallineSemistableComparison.Pb.Kap.ok_dvr_pf (l := p) (K := Bw.Kw.1)
  haveI := hD
  haveI := hV
  haveI : IsDiscreteValuationRing (Ow w) := (w.valuation E).valuationSubring_isDiscreteValuationRing
  obtain ⟨φ, hφ, hφi⟩ := UpperTheory.Gal.Seam.intMap E Ω p w A hA O Bw hB
  have hcard : Nat.card (IsLocalRing.ResidueField ↥(OK p Bw.Kw.1)) = p ^ resDeg p w := by
    rw [card_res_OK, GlobalTheory.AinfK.fK_eq_resDeg Bw hA hB]
  obtain ⟨C', u, hu, -, hOnto, -, hLies⟩ :=
    UpperTheory.Gal.Seam.bcCover E ↥Bw.Kw.1 (Ow w) ↥(OK p Bw.Kw.1) L (UpperTheory.Gal.Seam.kOf Bw) φ hφ H θ C
  have hirr := hφi ϖ hϖ
  obtain ⟨T', κ, hκ, hid'⟩ := UpperTheory.Ru.crystallineComparison.ptIdBC p (p ^ resDeg p w) n (Ow w) ↥(OK p Bw.Kw.1) φ ϖ hϖ hirr
    (dvd_pow_sub (pow_ne_zero _ hp.ne_zero) hcard hirr) C.Y C'.Y C.p C'.p u hu T (fun j => (hT j).1) hid
  refine ⟨hD, hV, hpos, hNv, hcard, C', hOnto hO, φ ϖ, T', γ, m, hirr, hid', fun j => ⟨(hκ j).2.2, ?_, (hT j).2.2⟩⟩
  exact hLies (γ j) (T j).Z (T j).p (T j).r (m j) (hT j).1 (hT j).2.1 (T' j).Z (κ j) (T' j).p (T' j).r (hκ j).1
    (hκ j).2.1.symm (hκ j).2.2
end UpperTheory.Ru.crystallineComparison
