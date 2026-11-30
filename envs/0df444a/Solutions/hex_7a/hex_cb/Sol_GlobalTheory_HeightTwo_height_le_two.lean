-- Prove2me | solution 1 for GlobalTheory.HeightTwo.height_le_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:56:12.456126+00:00
-- url     : https://prove2.me/submissions/a67d34eb-6ba1-4c64-bc0c-ed7a07a5c213

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_62.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_Taylor
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_37.hex_34.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CurveIntegerMultiplicationSeries
import Definitions.hex_1d.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_USideB
import Definitions.hex_df.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MultiplicationSeriesUnitCoeffNormLeStatement
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPOddMulSubTwoTorsionProductStatement
import Definitions.hex_e1.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeierstrassPIntegralOfMulIntegralGoodReductionStatement
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormWeierstrassPSubEqOneOfGood
import Definitions.hex_03.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FormalGroupHeightLeTwoGoodReduction
import Theorems.hex_9e.hex_b0.Thm_GlobalTheory_HeightTwo_weierstrassP_nat_mul_product_series_identity
import Theorems.hex_cc.hex_d7.Thm_GlobalTheory_HeightTwo_map_wpShift
import Theorems.hex_2c.hex_54.Thm_P2M_GlobalTheory_HeightTwo_map_rescale__c474a4739c01
import Theorems.hex_22.hex_67.Thm_GlobalTheory_HeightTwo_series_u
import Theorems.hex_68.hex_80.Thm_GlobalTheory_HeightTwo_homog_prod
import Theorems.hex_21.hex_ef.Thm_GlobalTheory_HeightTwo_coeff_prod_le
import Theorems.hex_93.hex_2c.Thm_GlobalTheory_HeightTwo_norm_two
import Theorems.hex_af.hex_44.Thm_GlobalTheory_HeightTwo_mulBy_eq_zSer
import Theorems.hex_a1.hex_b2.Thm_GlobalTheory_HeightTwo_odd_mul_sub_mem
import Theorems.hex_6d.hex_72.Thm_GlobalTheory_HeightTwo_wp_congr
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_HeightTwo_nat_mul_mem
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_f2.hex_58.Thm_Formalism_L2_Th1_A_coeffMem
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_14.hex_42.Thm_Formalism_L2_Th1_A_wSerFactor
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_ad.hex_72.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_cc_mulBy
import Theorems.hex_d6.hex_e4.Thm_Formalism_L2_Th1_C_USideA_cc_mulBy
import Theorems.hex_e2.hex_a9.Thm_Formalism_L2_Th1_C_USideB_cc_mulBy
import Theorems.hex_35.hex_ed.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_logPair
import Theorems.hex_0e.hex_b5.Thm_Formalism_L2_Th1_C_WeierstrassCurveSeries_xIsWp
import Theorems.hex_7e.hex_f3.Thm_Formalism_L2_Th1_E_AnaSys_px_ptOf
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Th1_E_AnaSys_wpBridge
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_24.hex_ff.Thm_Formalism_L2_Th1_E_ScaledModelNorms_px_ptOf
import Theorems.hex_04.hex_a8.Thm_Formalism_L2_Th1_E_Tor_nat_mul_mem
import Theorems.hex_2f.hex_40.Thm_Formalism_L2_Th1_E_ptOfInt
import Theorems.hex_a1.hex_dc.Thm_Formalism_L2_Th1_E_wpBridge
import Theorems.hex_60.hex_93.Thm_Formalism_L2_Th1_F_EndoZ_wp_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_a2.hex_ff.Thm_Formalism_L2_Th1_F_ThreeTermRelation_wp_congr
import Theorems.hex_8b.hex_3c.Thm_Formalism_L2_Th1_F_kerRepsCard
import Theorems.hex_42.hex_2f.Thm_Formalism_L2_Th1_F_kerRepsExist
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_37.hex_d5.Thm_GlobalTheory_Honda_norm_weierstrassP_sub_eq_one_of_good
import Theorems.hex_e8.hex_53.Thm_GlobalTheory_Klein_DiffUnit_norm_two
import Theorems.hex_26.hex_f1.Thm_GlobalTheory_T_multiplication_series_unit_coeff_norm_le
import Theorems.hex_0f.hex_6f.Thm_GlobalTheory_T_weierstrassP_integral_of_mul_integral_good_reduction
import Theorems.hex_56.hex_d7.Thm_GlobalTheory_T_weierstrassP_odd_mul_sub_twoTorsion_product
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] GlobalTheory.latticePointEquiv_mk



set_option autoImplicit false
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM
noncomputable section
open GlobalTheory GlobalTheory.HeightTwo
open Formalism.L2.Th1.F Formalism.L2.Th1.F.Taylor Formalism.L2.Th1.C Formalism.L2.Th1.C.USideB Formalism.L2.Th1.C.WeierstrassCurveSeries
namespace GlobalTheory.HeightTwo
theorem _root_.solution (L : PeriodPair) (l : ℕ) [Fact l.Prime] (hl : 5 ≤ l) (ι : ℂ ≃+* ℂ_[l])
    (h2 : ‖ι L.g₂‖ ≤ 1) (h3 : ‖ι L.g₃‖ ≤ 1) (hΔ : ‖ι L.g₂ ^ 3 - 27 * ι L.g₃ ^ 2‖ = 1) :
    ∃ n, n ≤ l ^ 2 ∧ ‖coeff n (Formalism.L2.Th1.C.mulBy (Formalism.L2.Th1.A.logSer (Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃)))
      (Formalism.L2.Th1.A.expSer (Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃))) (l : ℂ_[l]))‖ = 1 := by
  classical
  set W := Formalism.L2.Th1.A.shortW (ι L.g₂) (ι L.g₃) with hW
  have hodd : Odd l := (Fact.out : l.Prime).odd_of_ne_two (by omega)
  have hl0 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h4 : ‖(4 : ℂ_[l])‖ = 1 := by
    rw [show (4 : ℂ_[l]) = 2 * 2 by norm_num, norm_mul, norm_two l hl, mul_one]
  have ha4 : ‖W.a₄‖ ≤ 1 := by
    change ‖-ι L.g₂ / 4‖ ≤ 1
    rwa [norm_div, norm_neg, h4, div_one]
  have ha6 : ‖W.a₆‖ ≤ 1 := by
    change ‖-ι L.g₃ / 4‖ ≤ 1
    rwa [norm_div, norm_neg, h4, div_one]
  have hz : ‖(0 : ℂ_[l])‖ ≤ 1 := by simp
  obtain ⟨hb2, -, -, hD⟩ := Formalism.L2.Th1.A.shortInv ℂ_[l] (ι L.g₂) (ι L.g₃)
  have hInt : Formalism.L2.Th1.E.IntCurve (Formalism.L2.Th1.E.curveL l L ι) :=
    ⟨hz, hz, hz, ha4, ha6, by rw [← hΔ, ← hD]; rfl⟩
  obtain ⟨-, hx, -, -, -, -, -, hzs, -⟩ := Formalism.L2.Th1.A.coeffMem ℂ_[l] W (Formalism.G.unitBall ℂ_[l]) hz hz hz ha4 ha6

  have key : ∀ s P : ℂ, s ∉ L.lattice → 2 * s ∈ L.lattice → (l : ℂ) * P ∈ L.lattice →
      s + P ∉ L.lattice ∧ ‖ι (L.weierstrassP (s + P))‖ ≤ 1 := by
    intro s P hs h2s hP
    have hm := odd_mul_sub_mem L hodd h2s hP
    have hn : (l : ℂ) * (s + P) ∉ L.lattice := fun h => hs (by simpa using sub_mem h hm)
    refine ⟨fun h => hn (nat_mul_mem L l h), GlobalTheory.T.weierstrassP_integral_of_mul_integral_good_reduction L l hl ι h2 h3 hΔ _ l hn ?_⟩
    rw [wp_congr L hm, ← Formalism.L2.Th1.E.AnaSys.px_ptOf l L ι s hs]
    exact (Formalism.L2.Th1.E.ptOfInt l L ι hInt s 2 two_pos (fun h => by have := Nat.le_of_dvd two_pos h; omega)
      (by simpa using h2s) hs).1
  set t := L.ω₁ / 2 with ht
  set t' := L.ω₂ / 2 with ht'
  have ht0 : t ∉ L.lattice := L.ω₁_div_two_notMem_lattice
  have ht0' : t' ∉ L.lattice := L.ω₂_div_two_notMem_lattice
  have ht2 : 2 * t ∈ L.lattice := by rw [ht, mul_div_cancel₀ _ two_ne_zero]; exact L.ω₁_mem_lattice
  have ht2' : 2 * t' ∈ L.lattice := by rw [ht', mul_div_cancel₀ _ two_ne_zero]; exact L.ω₂_mem_lattice
  have hp0 : t' + t ∉ L.lattice := fun h => by
    have := (PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice (L := L) (α := 1 / 2) (β := 1 / 2)).1
      (by convert h using 1; rw [ht, ht']; push_cast; ring)
    norm_num at this
  have hm0 : t' - t ∉ L.lattice := fun h => hp0 (by convert add_mem h ht2 using 1; ring)
  have hp2 : 2 * (t' + t) ∈ L.lattice := by rw [mul_add]; exact add_mem ht2' ht2
  have hm2 : 2 * (t' - t) ∈ L.lattice := by rw [mul_sub]; exact sub_mem ht2' ht2
  have hk0 : (l : ℂ) * 0 ∈ L.lattice := by simp
  have unit : ∀ P : ℂ, (l : ℂ) * P ∈ L.lattice → ‖ι (L.weierstrassP t') - ι (L.weierstrassP (t + P))‖ = 1 := by
    intro P hP
    have k1 := key t' 0 ht0' ht2' hk0
    have k2 := key t P ht0 ht2 hP
    have k3 := key _ P hp0 hp2 hP
    have k4 := key _ (-P) hm0 hm2 (by simpa using hP)
    rw [add_zero] at k1
    rw [add_assoc] at k3
    rw [show t' - t + -P = t' - (t + P) by ring] at k4
    exact GlobalTheory.Honda.norm_weierstrassP_sub_eq_one_of_good L l hl ι h2 h3 hΔ _ _ k1.1 k2.1 k3.1 k4.1 k1.2 k2.2 k3.2 k4.2
  have hst : MulStable L l := fun ω h => nat_mul_mem L l h
  obtain ⟨S, hS⟩ := kerRepsExist L l hl0 hst
  have hcard : S.card + 1 = l ^ 2 := by
    have := kerRepsCard L l S hl0 hst hS
    rw [Complex.normSq_natCast, ← sq] at this
    exact_mod_cast this
  have h0S : (0 : ℂ) ∉ S := fun h => (hS.1 0 h).2 (zero_mem _)
  have hprod := GlobalTheory.T.weierstrassP_odd_mul_sub_twoTorsion_product L l S t hodd hS ht0 ht2
  have hins : ∀ P ∈ insert (0 : ℂ) S, (l : ℂ) * P ∈ L.lattice := by
    intro P hP
    rcases Finset.mem_insert.1 hP with rfl | hP
    exacts [hk0, (hS.1 P hP).1]

  have hzser := congrArg (PowerSeries.map (ι : ℂ →+* ℂ_[l])) (weierstrassP_nat_mul_product_series_identity L l _ hl0 S _ _ hprod)
  have hbr : Formalism.L2.Th1.A.wpReg W = PowerSeries.map (ι : ℂ →+* ℂ_[l]) (pSeries L) := Formalism.L2.Th1.E.wpBridge l L ι
  simp only [map_mul, map_prod, map_rescale', map_wpShift, ← hbr, map_natCast] at hzser
  have hX : XIsWp (Formalism.L2.Th1.A.wpReg W) (Formalism.L2.Th1.A.logSer W) (Formalism.L2.Th1.A.xS W) 0 := by
    have := xIsWp W
    rwa [hb2, zero_div] at this
  have hu := series_u (logPair W) hX _ _ S _ _ hzser
  rw [← hcard]
  refine GlobalTheory.T.multiplication_series_unit_coeff_norm_le ℂ_[l] (Formalism.L2.Th1.A.xS W) _ (ι (L.weierstrassP t)) (ι (L.weierstrassP t')) S.card
    (Polynomial.C ((l : ℂ_[l]) ^ 2) * ∏ P ∈ S, (Polynomial.X - Polynomial.C (ι (L.weierstrassP P))))
    (Polynomial.C 1 * ∏ P ∈ insert 0 S, (Polynomial.X - Polynomial.C (ι (L.weierstrassP (t + P)))))
    hx (Formalism.L2.Th1.A.wSerFactor ℂ_[l] W).2.2.2.1 ?_ (cc_mulBy (logPair W) _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [mulBy_eq_zSer]; exact hzs l
  · simpa using (key t 0 ht0 ht2 hk0).2
  · simpa using (key t' 0 ht0' ht2' hk0).2
  · rw [map_one, one_mul]; exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  · rw [map_one, one_mul, Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_insert_of_notMem h0S]
  · rw [map_one, one_mul]
    exact coeff_prod_le _ _ fun P hP => (key t P ht0 ht2 (hins P hP)).2
  · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]
  · have hm := odd_mul_sub_mem L hodd ht2' hk0
    rw [add_zero] at hm
    have h := congrArg ι (hprod t' fun h => ht0' (by simpa using sub_mem h hm))
    rw [wp_congr L hm] at h
    simp only [map_mul, map_sub, map_prod, map_pow, map_natCast] at h
    have hu0 := unit 0 hk0
    rw [add_zero] at hu0
    have hne : ι (L.weierstrassP t') - ι (L.weierstrassP t) ≠ 0 := fun h => by simp [h] at hu0
    rw [mul_right_comm, mul_comm] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X]
    rw [mul_left_cancel₀ hne h, norm_prod]
    exact Finset.prod_eq_one fun P hP => unit P (hS.1 P hP).1
  · rw [homog_prod S _ _ _ _ rfl, homog_prod (insert 0 S) _ _ _ (S.card + 1) (Finset.card_insert_of_notMem h0S),
      Finset.prod_insert h0S, add_zero, map_one, one_mul]
    exact hu
end GlobalTheory.HeightTwo
