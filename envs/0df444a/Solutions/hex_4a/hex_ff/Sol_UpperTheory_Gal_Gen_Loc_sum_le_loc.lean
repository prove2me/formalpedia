-- Prove2me | solution 1 for UpperTheory.Gal.Gen.Loc.sum_le_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:41:42.618469+00:00
-- url     : https://prove2.me/submissions/b41571dc-b825-433f-8b6b-ad0107f6e6eb

import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_LocRho
import Definitions.hex_b3.hex_c0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_BlockBoundTheorem
import Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WtSizeOver
import Definitions.hex_f4.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_CAllFin
import Theorems.hex_68.hex_cd.Thm_UpperTheory_Gal_Gen_Loc_sum_le_of_mem
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6b.hex_2e.Thm_Formalism_FourierDecayAlt_P_S6x6_conj_conj
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_79.hex_b9.Thm_Formalism_MainNotions_DIV_Ev_ge
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_f2.hex_35.Thm_Formalism_MainNotions_ExistsIdealDenominator_conj_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_bb.hex_ed.Thm_Formalism_MainNotions_Gaps_LevGap_conj_conj
import Theorems.hex_2e.hex_c4.Thm_Formalism_MainNotions_LatticeVariant_conj_conj
import Theorems.hex_f9.hex_03.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_KAV_conj_conj
import Theorems.hex_ba.hex_b7.Thm_Formalism_MainNotions_UnusedSlot33_CMIdealEquivalence_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_a3.hex_5d.Thm_GlobalTheory_ConjReading_conj_conj
import Theorems.hex_32.hex_ac.Thm_GlobalTheory_EX_Scales_mem_univ
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_8e.hex_b8.Thm_GlobalTheory_FixedPrimeNorm_conj_conj
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_GalChar_conj_conj
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_08.hex_38.Thm_GlobalTheory_InertSign_conj_conj
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_68.hex_3d.Thm_GlobalTheory_LFun_InertChart_conj_conj
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_73.hex_b1.Thm_GlobalTheory_LocLanglands_IsTateEps_ne_zero
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_3a.hex_90.Thm_GlobalTheory_LowTypeDetermined_conj_conj
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_e3.hex_f5.Thm_GlobalTheory_Mem_InfGroup_conj_conj
import Theorems.hex_c2.hex_eb.Thm_GlobalTheory_NormSum_VacMove_conj_conj
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_38.hex_57.Thm_GlobalTheory_UnRep_Compare_conj_conj
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_a4.hex_17.Thm_PI_CMT_conj_conj
import Theorems.hex_83.hex_34.Thm_PI_TCS_TrE_span
import Theorems.hex_f3.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_TraceIntegralBasis_conj_conj
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU
open GlobalTheory.CongW (IntMat wtSize HasTypeVec IsIntegralOpW OverPair wtSizeOver)
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Gen UpperTheory.Gal.Gen.Loc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
open Classical
namespace UpperTheory.Gal.Gen.Loc
theorem _root_.solution {l : ℕ} [Fact l.Prime] (ι : Qbar l ≃+* ℂ) (W : Wt E a) (u : InfinitePlace E → HeightOneSpectrum (𝓞 E))
    (hu : ∀ v, ((l : ℕ) : 𝓞 E) ∈ (u v).asIdeal ∧ ∀ x : 𝓞 E, x ∈ (u v).asIdeal → ‖ι.symm (v.embedding (x : E))‖ < 1)
    (g : UA E a) : ∑ v ∈ Finset.univ.filter (fun v => cLoc (u v) g ≠ 1), 2 * sz (W v) ≤
      ∑ᶠ (w : HeightOneSpectrum (𝓞 E)) (_ : ((l : ℕ) : 𝓞 E) ∈ w.asIdeal ∧ cLoc w g ≠ 1), wtSizeOver ι W.at w := by
  have hl0 : Ideal.span {((l : ℕ) : 𝓞 E)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  have hfin : {w : HeightOneSpectrum (𝓞 E) | ((l : ℕ) : 𝓞 E) ∈ w.asIdeal ∧ cLoc w g ≠ 1}.Finite :=
    (Ideal.finite_factors hl0).subset fun w hw => Ideal.dvd_span_singleton.2 hw.1
  have e := finsum_mem_eq_finite_toFinset_sum (fun w => wtSizeOver ι W.at w) hfin
  refine le_trans ?_ e.ge
  rw [← Finset.sum_fiberwise_of_maps_to (t := hfin.toFinset) (g := u) fun v hv =>
    hfin.mem_toFinset.2 ⟨(hu v).1, (Finset.mem_filter.1 hv).2⟩]
  refine Finset.sum_le_sum fun w _ => sum_le_of_mem W _ _ fun v hv => ?_
  obtain rfl : u v = w := (Finset.mem_filter.1 hv).2
  refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl (hu v).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inr fun x hx => ?_⟩⟩
  have := (hu v).2 x hx
  rwa [ComplexEmbedding.conjugate_coe_eq, IsCMField.complexEmbedding_complexConj, Complex.conj_conj]
end UpperTheory.Gal.Gen.Loc
