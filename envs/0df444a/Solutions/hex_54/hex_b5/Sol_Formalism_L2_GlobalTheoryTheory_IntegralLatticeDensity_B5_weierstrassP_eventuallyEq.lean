-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.weierstrassP_eventuallyEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:53:40.162878+00:00
-- url     : https://prove2.me/submissions/b0448266-7140-4a1b-a2d7-4b3b06fdacf7

import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_8f.hex_24.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_WeierstrassPEventuallyEq
import Theorems.hex_c2.hex_36.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_wp_eq
import Theorems.hex_79.hex_58.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_wpe_eventually
import Theorems.hex_2e.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_WeierstrassODE_diff_identity
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
open NumberField Classical
open Formalism.BasicNotions (D7)
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (IsLat jL Uniformization CMTransitive)
open Formalism.MainNotions.TaylorLogMetric (lamOf)
open Filter Topology
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
theorem _root_.solution (L L' : PeriodPair) (h2 : L.g₂ = L'.g₂) (h3 : L.g₃ = L'.g₃) :
    L.weierstrassP =ᶠ[𝓝[≠] 0] L'.weierstrassP := by
  set f := L.weierstrassPExcept 0
  set F := L'.weierstrassPExcept 0
  set f' := L.derivWeierstrassPExcept 0
  set F' := L'.derivWeierstrassPExcept 0
  have hf : AnalyticAt ℂ f 0 := L.analyticAt_weierstrassPExcept 0
  have hF : AnalyticAt ℂ F 0 := L'.analyticAt_weierstrassPExcept 0
  have hf' : AnalyticAt ℂ f' 0 := L.analyticAt_derivWeierstrassPExcept 0
  have hF' : AnalyticAt ℂ F' 0 := L'.analyticAt_derivWeierstrassPExcept 0
  have hw : AnalyticAt ℂ (fun z => f z - F z) 0 := hf.sub hF
  suffices hw0 : ∀ᶠ z in 𝓝 (0:ℂ), f z - F z = 0 by
    filter_upwards [nhdsWithin_le_nhds hw0] with z hz
    rw [WeierstrassODE.wp_eq, WeierstrassODE.wp_eq]; linear_combination hz
  by_contra hne
  obtain ⟨n, g, hg, hg0, hwg⟩ := hw.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hne
  simp only [sub_zero, smul_eq_mul] at hwg

  have hder : ∀ᶠ z in 𝓝 (0:ℂ), z * (f' z - F' z) = z ^ n * (n * g z + z * deriv g z) := by
    filter_upwards [WeierstrassODE.wpe_eventually L, WeierstrassODE.wpe_eventually L', hg.eventually_analyticAt,
      hwg.eventually_nhds] with z h1 h1' hgz hwz
    have d1 : HasDerivAt (fun y => f y - F y) (f' z - F' z) z := h1.1.sub h1'.1
    have d2 : HasDerivAt (fun y => f y - F y) (n * z ^ (n - 1) * g z + z ^ n * deriv g z) z :=
      ((hasDerivAt_pow n z).mul hgz.differentiableAt.hasDerivAt).congr_of_eventuallyEq hwz
    rw [d1.unique d2]
    rcases n with _ | m
    · simp
    · push_cast; ring
  have hid : ∀ᶠ z in 𝓝[≠] (0:ℂ), (n * g z + z * deriv g z) *
        (z ^ 3 * (f' z + F' z) - 4) - g z *
        (4 * ((1 + z ^ 2 * f z) ^ 2 + (1 + z ^ 2 * f z) * (1 + z ^ 2 * F z)
          + (1 + z ^ 2 * F z) ^ 2) - L.g₂ * z ^ 4) = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hder,
      nhdsWithin_le_nhds (WeierstrassODE.wpe_eventually L), nhdsWithin_le_nhds (WeierstrassODE.wpe_eventually L'),
      nhdsWithin_le_nhds hwg] with z hz0 hd h1 h1' hwz
    have hz0' : z ≠ 0 := hz0
    have e := WeierstrassODE.diff_identity L L' h2 h3 z hz0' (h1.2 hz0') (h1'.2 hz0')
    rw [hd, hwz] at e
    apply mul_left_cancel₀ (pow_ne_zero n hz0')
    linear_combination e
  have hcont : ContinuousAt (fun z => (n * g z + z * deriv g z) *
        (z ^ 3 * (f' z + F' z) - 4) - g z *
        (4 * ((1 + z ^ 2 * f z) ^ 2 + (1 + z ^ 2 * f z) * (1 + z ^ 2 * F z)
          + (1 + z ^ 2 * F z) ^ 2) - L.g₂ * z ^ 4)) 0 := by
    have hgd : AnalyticAt ℂ (deriv g) 0 := hg.deriv
    apply AnalyticAt.continuousAt (𝕜 := ℂ)
    fun_prop
  have hlim := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (EventuallyEq.symm hid))
  simp at hlim
  have : (4 * (n : ℂ) + 12) * g 0 = 0 := by linear_combination -hlim
  rcases mul_eq_zero.mp this with h | h
  · have : (4 * n + 12 : ℕ) = (0 : ℂ) := by push_cast; exact h
    exact absurd (Nat.cast_eq_zero.mp this) (by omega)
  · exact hg0 h
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5
