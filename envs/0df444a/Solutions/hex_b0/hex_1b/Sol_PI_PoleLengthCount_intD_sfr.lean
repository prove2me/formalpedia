-- Prove2me | solution 1 for PI.PoleLengthCount.intD_sfr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:55:29.549863+00:00
-- url     : https://prove2.me/submissions/278ea01f-5bfe-445d-898b-1e26a9f35098

import Definitions.hex_81.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LeOrdASmulOsK
import Definitions.hex_e0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HasseOrderBound_CompositionalInverseSymm
import Definitions.hex_77.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_LiftMul
import Theorems.hex_f1.hex_cf.Thm_PI_PoleLengthCount_ord_sum_nonneg
import Theorems.hex_1c.hex_e1.Thm_PI_PoleLengthCount_ord_mul_nonneg
import Theorems.hex_87.hex_4d.Thm_PI_PoleLengthCount_ord_prod_nonneg
import Theorems.hex_ff.hex_2c.Thm_PI_PoleLengthCount_ord_pow_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_fb.hex_34.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_sfr
import Theorems.hex_6e.hex_f6.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_sec
import Theorems.hex_eb.hex_47.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_algebraMap
import Theorems.hex_7d.hex_ee.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isDVRAt_of_curve
import Theorems.hex_15.hex_32.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_isUnif_of_curve
import Theorems.hex_f9.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ord_nonneg
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_49.hex_3a.Thm_PI_HJP_H_mul
import Theorems.hex_b9.hex_f9.Thm_PI_HasseOrdBdW_compositionalInverseSymm
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable {G : GlobalFamilyData X ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la)
variable {Q}
namespace PI.PoleLengthCount
theorem _root_.solution (hC : Q.InCurve) (u : Fin G.N → OsK X la G.w) (hu : uSpec G la u)
    (ho : ∀ (ζ : PtsG G la) col, 0 ≤ ord (unifO X la G.N) ζ (u col)) (i : Fin (WeightFamilies.dimY D j + 1)) :
    IntD G la (sfr X la G.w i : Lw X la G.w) := by
  classical
  have hU := isUnif_of_curve Q hC
  choose fk hfk1 hfk2 using hu
  choose mq hmq hfq using fun q : Idx D j G.N →₀ ℕ => PI.HasseOrdBdW.compositionalInverseSymm X la G.w 1 q
  intro γ
  set c : (Idx D j G.N →₀ ℕ) → Fin G.N → Kp X la G.N :=
    fun q k => algebraMap (Op X la G.N) (Kp X la G.N) (hasseOp X la G.N q (Tv X la G.N (i, k))) with hc
  refine ⟨∑ q ∈ antidiagonal γ, (mq q.2 : ↥(Frac0 X la G.w)) *
      ((∑ k, c q.1 k • fk k) * ∏ k, fk k ^ q.2 ((0 : Fin (WeightFamilies.dimY D j + 1)), k)), ?_, fun ζ => ?_⟩
  · have e0 : (sfr X la G.w i : Lw X la G.w) =
        algebraMap (Rp X la G.N) (Lw X la G.w) (sec X la G.w i) * w0inv X la G.w ^ 1 := by
      rw [coe_sfr, frac_apply]
    show _ = PI.HJP.H X la G.w γ (sfr X la G.w i : Lw X la G.w)
    rw [e0, PI.HJP.H_mul]
    push_cast
    refine Finset.sum_congr rfl fun q _ => ?_
    have hA : PI.HJP.H X la G.w q.1 (algebraMap (Rp X la G.N) (Lw X la G.w) (sec X la G.w i)) =
        algebraMap (Rp X la G.N) (Lw X la G.w) (∑ k, c q.1 k • emb X la G.N (X.inc wL (G.w k))) := by
      exact (hasse_algebraMap X la G.w q.1 (sec X la G.w i)).trans
        (congrArg (algebraMap (Rp X la G.N) (Lw X la G.w)) (by rw [hasseRp_sec]))
    have hB : PI.HJP.H X la G.w q.2 (w0inv X la G.w ^ 1) = (mq q.2 : Lw X la G.w) *
        algebraMap (Rp X la G.N) (Lw X la G.w) (∏ k, emb X la G.N (X.inc wL (G.w k)) ^ q.2 (0, k)) *
          w0inv X la G.w ^ (1 + q.2.sum fun _ n => n) := hfq q.2
    rw [hA, hB]
    by_cases hm : mq q.2 = 0
    · simp [hm]
    · have hn := hmq q.2 hm
      simp only [hfk1, map_sum, map_prod, map_pow, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply (Kp X la G.N) (Rp X la G.N) (Lw X la G.w)]
      rw [← hn, pow_add, ← Finset.prod_pow_eq_pow_sum]
      simp only [mul_pow, Finset.prod_mul_distrib]
      have e1 : ∀ (A E : Fin G.N → Lw X la G.w) (y : Lw X la G.w),
          ∑ k, A k * (E k * y) = (∑ k, A k * E k) * y := fun A E y => by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e1]
      ring
  · rw [map_sum]
    refine ord_sum_nonneg hC ζ _ _ fun q _ => ?_
    have := isDVRAt_of_curve Q hC ζ
    rw [map_mul, map_mul, map_intCast]
    refine ord_mul_nonneg hC ζ (ord_nonneg ζ hU (intCast_mem _ _)) (ord_mul_nonneg hC ζ ?_ ?_)
    · rw [map_sum]
      refine ord_sum_nonneg hC ζ _ _ fun k _ => ?_
      rw [map_smul, hfk2, hc, algebraMap_smul, Algebra.smul_def]
      exact ord_mul_nonneg hC ζ (ord_nonneg ζ hU (Subalgebra.algebraMap_mem _ _)) (ho ζ k)
    · rw [map_prod]
      refine ord_prod_nonneg hC ζ _ _ fun k _ => ?_
      rw [map_pow, hfk2]
      exact ord_pow_nonneg hC ζ (ho ζ k) _
end PI.PoleLengthCount
