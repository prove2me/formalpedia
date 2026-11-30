-- Prove2me | solution 1 for GlobalTheory.HWL.Disc.ev_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:12:12.240116+00:00
-- url     : https://prove2.me/submissions/d6588fc2-63af-464b-99b8-ac01f126bcc5

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
import Theorems.hex_60.hex_1a.Thm_GlobalTheory_HWL_Disc_SC_mul
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_HWL_Disc_sc_coe
import Theorems.hex_22.hex_5e.Thm_GlobalTheory_HWL_Disc_Ev_unique
import Theorems.hex_2d.hex_b2.Thm_GlobalTheory_HWL_Disc_Ev_smul
import Theorems.hex_ee.hex_c4.Thm_GlobalTheory_HWL_Disc_ev_coe
import Theorems.hex_51.hex_46.Thm_GlobalTheory_HWL_Disc_exists_ev
import Theorems.hex_3f.hex_31.Thm_GlobalTheory_HWL_Disc_Ev_mul
import Theorems.hex_22.hex_84.Thm_GlobalTheory_HWL_Disc_sc_lg
import Theorems.hex_84.hex_23.Thm_GlobalTheory_HWL_Disc_Ev_derivative_log
import Theorems.hex_3a.hex_8d.Thm_GlobalTheory_HWL_Disc_exists_log_factor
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
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]
variable [CompleteSpace K]
variable [CharZero K]
namespace GlobalTheory.HWL.Disc
theorem _root_.solution (hn : ∀ m : ℕ, ‖(m : K)⁻¹‖ ≤ m) {ζ : K} (hζ : ‖ζ - 1‖ < 1) {n : ℕ} (hn0 : n ≠ 0) (h1 : ζ ^ n = 1) :
    Ev (C ζ * exp K - 1) (lg K) X := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  set y : K⟦X⟧ := C ζ * exp K - 1 with hy
  have hy0 : constantCoeff y = ζ - 1 := by simp [hy]
  have hy1 : ‖constantCoeff y‖ < 1 := by rwa [hy0]
  obtain ⟨e, he⟩ := exists_ev hy1 (sc_lg hn)
  obtain ⟨g, hg, hfac⟩ := exists_log_factor hn n
  obtain ⟨G, hG⟩ := exists_ev hy1 hg
  have h2 := Ev.mul hy1 (sc_coe ((1 + Polynomial.X) ^ (n + 1) - 1)) hg (ev_coe y _) hG
  simp only [Polynomial.coe_sub, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
    map_sub, map_pow, map_add, map_one, Polynomial.aeval_X] at h2
  rw [← hfac] at h2
  have h3 := congrArg constantCoeff ((he.smul _).unique h2)
  have hc : constantCoeff e = 0 := by
    have h1' : ζ ^ (n + 1) = 1 := h1
    have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    simpa [hy0, h1', hne] using h3
  have hd := he.derivative_log hy1
  have hne : 1 + y ≠ 0 := fun h0 => by
    have h4 : ζ = 0 := by simpa [hy0] using congrArg constantCoeff h0
    simp [h4] at h1
  have : e = X := by
    refine derivative.ext (mul_right_cancel₀ hne ?_) (by simp [hc])
    rw [hd, hy]
    simp [Derivation.leibniz, derivative_exp]
  exact this ▸ he
end GlobalTheory.HWL.Disc
