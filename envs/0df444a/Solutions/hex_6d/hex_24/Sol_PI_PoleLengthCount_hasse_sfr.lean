-- Prove2me | solution 1 for PI.PoleLengthCount.hasse_sfr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:31:46.685615+00:00
-- url     : https://prove2.me/submissions/5d4ca656-d317-409d-acc8-4a4f00f8d1e3

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Theorems.hex_0b.hex_03.Thm_PI_PoleLengthCount_section_mul_inverse_completion
import Theorems.hex_5e.hex_d4.Thm_PI_PoleLengthCount_coe_sfr_Lc
import Theorems.hex_97.hex_b3.Thm_PI_PoleLengthCount_hasse_section_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ad.hex_fc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_zero
import Theorems.hex_18.hex_0d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_of_mul_eq
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace PI.PoleLengthCount
theorem _root_.solution {β : Idx D j N →₀ ℕ} (hβ : NoRow0 β) (i : Fin (WeightFamilies.dimY D j + 1)) :
    hasse X la w β ((sfr X la w i : ↥(Frac0 X la w)) : Lw X la w) =
      algebraMap (Rp X la N) (Lc X la w) (hasseRp X la N β (sec X la w i)) * w0c X la w := by
  rw [coe_sfr_Lc]
  have hy : algebraMap (Rp X la N) (Lc X la w) (sec X la w 0) *
      (algebraMap (Rp X la N) (Lc X la w) (sec X la w i) * w0c X la w) =
      algebraMap (Rp X la N) (Lc X la w) (sec X la w i) := by
    rw [mul_left_comm, section_mul_inverse_completion, mul_one]
  have h := hasse_of_mul_eq X la w β hy
  rw [Finset.sum_eq_single ((0 : Idx D j N →₀ ℕ), β)] at h
  · rw [hasseRp_zero] at h
    dsimp only at h
    calc hasse X la w β (algebraMap (Rp X la N) (Lc X la w) (sec X la w i) * w0c X la w)
        = (algebraMap (Rp X la N) (Lc X la w) (sec X la w 0) * w0c X la w) *
            hasse X la w β (algebraMap (Rp X la N) (Lc X la w) (sec X la w i) * w0c X la w) := by
          rw [section_mul_inverse_completion, one_mul]
      _ = _ := by rw [mul_comm (algebraMap _ _ _) (w0c X la w), mul_assoc, h, mul_comm]
  · rintro ⟨q1, q2⟩ hq hne
    rw [mem_antidiagonal] at hq
    dsimp only at hq
    have hq1 : q1 ≠ 0 := by
      rintro rfl
      apply hne
      rw [zero_add] at hq
      rw [hq]
    have hn : NoRow0 q1 := fun k => by
      have h1 := congrArg (fun f : Idx D j N →₀ ℕ => f (0, k)) hq
      simp only [Finsupp.add_apply] at h1
      have h2 := hβ k
      omega
    rw [hasse_section_eq_zero X la w hn hq1, map_zero, zero_mul]
  · intro h'
    exact absurd (mem_antidiagonal.2 (zero_add β)) h'
end PI.PoleLengthCount
