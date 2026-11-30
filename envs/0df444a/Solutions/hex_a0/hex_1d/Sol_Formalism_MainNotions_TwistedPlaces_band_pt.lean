-- Prove2me | solution 1 for Formalism.MainNotions.TwistedPlaces.band_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:56:28.312754+00:00
-- url     : https://prove2.me/submissions/40d577a9-cc1a-40cc-b374-7a5040a5e8aa

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_7e.hex_ab.Thm_P2M_Formalism_MainNotions_TwistedPlaces_w___le_b__06c138964c5a
import Theorems.hex_82.hex_25.Thm_P2M_Formalism_MainNotions_TwistedPlaces_b__le_c1102b2fd804
import Theorems.hex_63.hex_5c.Thm_P2M_Formalism_MainNotions_TwistedPlaces_band_w___2ec3a6b314de
import Theorems.hex_fa.hex_16.Thm_Formalism_MainNotions_TwistedPlaces_r_mul_eta_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL
namespace Formalism.MainNotions.TwistedPlaces
theorem _root_.solution {l : ℕ} (hl : 2 ≤ l) :
    Real.log l * ((D.R.r : ℝ) * eta₃ L * bandI L C l) ≤
      16 * D.R.m * L.sc.b * (Real.log l / l) + (if (l : ℝ) ≤ 2 * C then 4 * D.R.m * L.sc.b * Real.log l else 0) := by
  classical
  have hlog : 0 ≤ Real.log (l : ℝ) := Real.log_natCast_nonneg l
  have hm := m_ge_one D
  have hb := one_le_b L
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hre := r_mul_eta_le L hC P hPar hL
  have hw := w''_le_b' L
  have hb' := b'_le L hC P hPar hL
  have hR0 : 0 ≤ 16 * D.R.m * L.sc.b * (Real.log l / l) := by positivity
  have hI0 : 0 ≤ (if (l : ℝ) ≤ 2 * C then 4 * D.R.m * L.sc.b * Real.log l else 0) := by
    split_ifs <;> positivity
  by_cases hI : bandI L C l = 1
  · rw [hI, mul_one]
    by_cases hc : 2 * C ≤ l
    · have hw' := band_w'' L hC P hPar hL hc (by omega) hI
      have : (D.R.r : ℝ) * eta₃ L ≤ 16 * D.R.m * L.sc.b / l := by
        calc (D.R.r : ℝ) * eta₃ L ≤ 4 * D.R.m * L.sc.w'' D.R.n := hre
          _ ≤ 4 * D.R.m * (4 * L.sc.b / l) := by gcongr
          _ = 16 * D.R.m * L.sc.b / l := by ring
      have : Real.log l * ((D.R.r : ℝ) * eta₃ L) ≤ 16 * D.R.m * L.sc.b * (Real.log l / l) := by
        calc Real.log l * ((D.R.r : ℝ) * eta₃ L) ≤ Real.log l * (16 * D.R.m * L.sc.b / l) :=
              mul_le_mul_of_nonneg_left this hlog
          _ = 16 * D.R.m * L.sc.b * (Real.log l / l) := by ring
      linarith
    · push_neg at hc
      rw [if_pos hc.le]
      have : (D.R.r : ℝ) * eta₃ L ≤ 4 * D.R.m * L.sc.b := by
        calc (D.R.r : ℝ) * eta₃ L ≤ 4 * D.R.m * L.sc.w'' D.R.n := hre
          _ ≤ 4 * D.R.m * L.sc.b := by gcongr; linarith
      have : Real.log l * ((D.R.r : ℝ) * eta₃ L) ≤ 4 * D.R.m * L.sc.b * Real.log l := by
        calc Real.log l * ((D.R.r : ℝ) * eta₃ L) ≤ Real.log l * (4 * D.R.m * L.sc.b) :=
              mul_le_mul_of_nonneg_left this hlog
          _ = _ := by ring
      linarith
  · have : bandI L C l = 0 := by
      unfold bandI at hI ⊢; split_ifs at hI ⊢ <;> simp_all
    rw [this]; simp only [mul_zero]; linarith
end Formalism.MainNotions.TwistedPlaces
