-- Prove2me | solution 1 for GlobalTheory.IopRead.inId_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:10.847483+00:00
-- url     : https://prove2.me/submissions/075b9f71-a05c-4bfb-bece-fb28ac133f69

import Mathlib
import Definitions.hex_9d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApprox
import Definitions.hex_e5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergFinitePointReadsClassicalTranslation
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndexStandardInfSkewThetaLatticeEqAbsNormPow
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulConjSmul
import Definitions.hex_07.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleAtOfIrreducibleTame
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_0e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumInfPartIntegralOneSubMem
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
import Definitions.hex_66.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalFinitePartMemHomLatticeCompletionIff
import Definitions.hex_2b.hex_d9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FinPartDetAtInvInt
import Definitions.hex_d5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCOfSd
import Theorems.hex_bb.hex_b0.Thm_GlobalTheory_IopRead_coprime_conj
import Theorems.hex_0b.hex_ed.Thm_GlobalTheory_IopRead_mem_latRat_iff
import Theorems.hex_92.hex_55.Thm_GlobalTheory_IopRead_bb_ne_zero
import Theorems.hex_7c.hex_3c.Thm_GlobalTheory_IopRead_mul_mem_idGrp
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_22.hex_c0.Thm_Formalism_ELL_EulerSeries_Agree_mul_right
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_15.hex_bf.Thm_Formalism_FourierDecayAlt_P_AnisotropicColumnSums_gram
import Theorems.hex_56.hex_36.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_gram
import Theorems.hex_1c.hex_e0.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_mul_right
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0d.hex_bb.Thm_Formalism_L2_Col_BasePi_coe_ne_zero
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_18.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SD_bb_ne_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_60.hex_05.Thm_GlobalTheory_Grow_IsQuotIntL1_mul_right
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_Grow_RapidDec_mul_right
import Theorems.hex_70.hex_4a.Thm_GlobalTheory_IdemIntegral_toEAf_mem_of_finPart_mem
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2e.hex_8f.Thm_GlobalTheory_LatVac_latO_induction
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_82.hex_2f.Thm_GlobalTheory_SkewLatSelfDual_coe_ne_zero
import Theorems.hex_0f.hex_08.Thm_GlobalTheory_SkewLatSelfDual_conj_smul_ne_bot
import Theorems.hex_95.hex_a9.Thm_GlobalTheory_SkewLatSelfDual_mem_skewLat
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_bd.hex_f8.Thm_GlobalTheory_StdRead_GoodMod_ne_bot
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.MainNotions.TaylorLogMetric (VC embT tor0 lamOf Th La Iop Qbar lamC)
open Formalism.MainNotions.StandardLatticesGL3 (TT stdL pt oddE0 Wd La0 Crv inc OhE IntU)
open GlobalTheory.NormSum (Pair intG)
open GlobalTheory.FunObj.SqNum (hatId CongOne skewLat unitBlock cosetVec)
open GlobalTheory.NormExact (Reads Setup IsFinIdl HasFinPart finPt)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (InId IsUnitDet unitChar stdFst)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StdRead
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.LatVac
open Formalism.L2.DIV (idS oToS cmpS cmpS_inj cmpS_surj starO starO_coe)
noncomputable section
open GlobalTheory GlobalTheory.IopRead
variable {D : D7}
variable {S T : HSp D}
set_option maxHeartbeats 1600000
namespace GlobalTheory.IopRead
theorem _root_.solution (hc : D.host.ccK = ⊤) (hS : S.gram = 1) {e : AE D} {𝔪 : Ideal (𝓞 D.host.E)} (h : GoodMod e 𝔪)
    {u : WO S T} (hu : u ∈ latO S T (stdL D S.rank : Set (Fin S.rank → D.host.E))
      (skewLat D 𝔪 T.rank : Set (Fin T.rank → D.host.E)) fun _ => True) (i : Fin T.rank) (j : Fin S.rank) :
    toEAf D (e * u i j) ∈ idGrp 𝔪 := by
  have hcop := coprime_conj h
  have h𝔪 := h.ne_bot
  obtain ⟨SS, c, ⟨⟨es, hes, he⟩, -⟩, hpos, h𝔪e, hb⟩ := h
  obtain ⟨μ, hμ, β, hβ, hsum⟩ := Ideal.isCoprime_iff_exists.1 (hb.mul_right hcop)
  have hβP : ∀ P ∈ SS, β ∉ P.asIdeal := fun P hP hh => by
    have h1 : 𝔪 ≤ P.asIdeal := by
      rw [h𝔪e]
      exact Ideal.le_of_dvd ((dvd_pow_self _ (hpos P hP).ne').trans
        (Finset.dvd_prod_of_mem (fun w : Formalism.L2.DIV.Pl D.host.E => w.asIdeal ^ c w) hP))
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (hsum ▸ add_mem (h1 hμ) hh))
  have hb0 := bb_ne_zero D
  have hn0 := GlobalTheory.SkewLatSelfDual.coe_ne_zero (GlobalTheory.SkewLatSelfDual.conj_smul_ne_bot h𝔪)
  refine latO_induction (p := fun u => toEAf D (e * u i j) ∈ idGrp 𝔪) ?_ ?_ ?_ ?_ hu
  · intro α hα M hM
    have h1 := (mem_latRat_iff hc hS (GlobalTheory.SkewLatSelfDual.mem_skewLat (𝔪 := 𝔪)) M).1 hM i j
    have h2 := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem (𝓞 D.host.E)⁰ (P := D.host.E) hβ) h1
    rw [FractionalIdeal.coeIdeal_mul, Formalism.BasicNotions.Host.AA0, mul_mul_mul_comm, mul_inv_cancel₀ hb0, one_mul,
      mul_div_cancel₀ _ hn0] at h2
    obtain ⟨m, hm, hme⟩ := (FractionalIdeal.mem_coeIdeal _).1 h2
    have hme' : (m : D.host.E) = (β : D.host.E) * M i j := hme
    rw [he, Finset.sum_mul, show toEAf D (∑ P ∈ SS, es P * finTens α M i j) = ∑ P ∈ SS, toEAf D (es P * finTens α M i j) from
      map_sum (toEAf D).toAddMonoidHom _ SS]
    refine sum_mem fun P hP => ?_
    have hβ0 : β ≠ 0 := fun hh => hβP P hP (hh ▸ zero_mem _)
    have hβ0' : (β : D.host.E) ≠ 0 := fun hh => hβ0 (RingOfIntegers.ext hh)
    have h3 : finPart D (es P * incA D ((β : D.host.E)⁻¹)) ∈ intAE D := by
      by_contra hh
      exact hβP P hP (((hes P hP).2 β hβ0).2 hh)
    have h4 : finPart D (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E)) ∈ intAE D :=
      AddSubgroup.subset_closure ⟨α, hα, 1, rfl⟩
    have h5 := mul_mem_idGrp (mul_mem (GlobalTheory.IdemIntegral.toEAf_mem_of_finPart_mem h3)
      (GlobalTheory.IdemIntegral.toEAf_mem_of_finPart_mem h4)) hm
    have h6 : finTens α M i j = (pairA D.host.F 0 α ⊗ₜ[D.host.F] (1 : D.host.E)) * incA D (M i j) := by
      change _ = _ * ((1 : AF D.host.F) ⊗ₜ[D.host.F] M i j)
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rfl
    have h7 : incA D ((β : D.host.E)⁻¹) * incA D (m : D.host.E) = incA D (M i j) := by
      rw [← RingHom.map_mul, hme', inv_mul_cancel_left₀ hβ0']
    rw [← RingHom.map_mul, ← RingHom.map_mul, mul_right_comm, mul_assoc (es P), h7, mul_assoc, mul_comm (incA D _), ← h6] at h5
    exact h5
  · rw [Matrix.zero_apply, mul_zero, RingHom.map_zero]; exact zero_mem _
  · intro x y hx hy; rw [Matrix.add_apply, mul_add, RingHom.map_add]; exact add_mem hx hy
  · intro x hx; rw [Matrix.neg_apply, mul_neg, RingHom.map_neg]; exact neg_mem hx
end GlobalTheory.IopRead
