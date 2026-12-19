-- Prove2me | solution 1 for UpperTheory.Kd.C7.pRepUniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T19:13:04.291104+00:00
-- url     : https://prove2.me/submissions/6619f463-d2c4-4941-b8b4-bcf62e4f08e2

import Definitions.hex_f7.hex_f0.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresMono
import Definitions.hex_81.hex_57.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PresDl
import Definitions.hex_94.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_PowCompPow
import Definitions.hex_7b.hex_12.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_LangPolynomials_RepUniq
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_71.hex_63.Thm_Formalism_InvariantFactorPaths_G7_TwoS_cg_of_eq
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_78.hex_05.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_cg_of_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_a9.hex_6b.Thm_Formalism_MainNotions_V_ChiConj_symm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_52.hex_a2.Thm_GlobalTheory_Ord2_FirstDer_cg_of_eq
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_ae.hex_e4.Thm_UpperTheory_Kd_C7_pPresDl
import Theorems.hex_bd.hex_6b.Thm_UpperTheory_Kd_C7_pPresMono
import Theorems.hex_12.hex_2e.Thm_UpperTheory_Kd_C7_pUniq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
namespace UpperTheory.Kd.C7
private theorem lc_mono {R : Type} [CommRing R] {l m n n' : ℕ} {f g : PowerSeries R} (h : n' ≤ n)
    (H : LC l m n f g) : LC l m n' f g := by
  unfold LC at *
  exact Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h) H
private theorem lc_comb {R : Type} [CommRing R] {l m n : ℕ} {f f' g g' : PowerSeries R}
    (H : LC l m n f g) (H' : LC l m n f' g') (E : LC l m n g g') : LC l m n (f - f') 0 := by
  unfold LC at *
  have := Ideal.sub_mem _ (Ideal.add_mem _ H E) H'
  rw [map_sub, map_zero, sub_zero]
  convert this using 1
  ring
private theorem cg_of_eq {l : ℕ} [Fact l.Prime] (n : ℕ) {x y : Qbar l} (h : x = y) : Cg n x y := by
  unfold Cg
  rw [h, sub_self, norm_zero]
  exact norm_nonneg _
end UpperTheory.Kd.C7
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.Col
open UpperTheory UpperTheory.Kd UpperTheory.Kd.C7
namespace UpperTheory.Kd.C7
theorem _root_.solution : SRepUniq := by
  intro l _ hl2 Ω _ _ _ A hA j Φ c β ζ hζ Z Z' D D' hD hD' hZ
  obtain ⟨c₁, m₁, h₁⟩ := hD
  obtain ⟨c₂, m₂, h₂⟩ := hD'
  funext i
  rw [← sub_eq_zero]
  refine pUniq Φ.R l Φ.σ Φ.fl (D i - D' i) (max c₁ c₂ + 1) (max m₁ m₂ + 1) (fun m hm => ?_)
  obtain ⟨P, hP, hPD⟩ := h₁ m (by omega)
  obtain ⟨P', hP', hPD'⟩ := h₂ m (by omega)
  have hPn : BPres β A ζ Z m (m - max c₁ c₂) P :=
    pPresMono l hl2 Ω A hA c β ζ hζ Z Z m (m - c₁) (m - max c₁ c₂) P (by omega)
      (fun s _ => cg_of_eq _ rfl) hP
  have hPn' : BPres β A ζ Z m (m - max c₁ c₂) P' :=
    pPresMono l hl2 Ω A hA c β ζ hζ Z' Z m (m - c₂) (m - max c₁ c₂) P' (by omega)
      (fun s hs => cg_of_eq _ (hZ m s hs).symm) hP'
  have hE := (pPresDl l hl2 Ω A hA j Φ c β ζ hζ Z m (m - max c₁ c₂) (by omega) P P' hPn hPn' i).2
  have hcomb := lc_comb (lc_mono (by omega) (hPD i)) (lc_mono (by omega) (hPD' i)) hE
  have hfin := lc_mono (n' := m - (max c₁ c₂ + 1)) (by omega) hcomb
  rwa [Fr.tw, Fr.tw, ← map_sub] at hfin
end UpperTheory.Kd.C7
