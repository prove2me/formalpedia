-- Prove2me | solution 1 for GlobalTheory.ThetaShift.Wop_add_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:11:39.129242+00:00
-- url     : https://prove2.me/submissions/e7b795c9-961f-4b7f-b6fc-6a6275cfbbff

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ParabolicPointMembership
import Definitions.hex_7c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceNorm
import Definitions.hex_ec.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOddPrimePhaseConjInvariant
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Theorems.hex_6a.hex_6f.Thm_GlobalTheory_ThetaShift_qH_nsmul
import Theorems.hex_86.hex_e0.Thm_GlobalTheory_ThetaShift_qH_int
import Theorems.hex_b7.hex_eb.Thm_GlobalTheory_ThetaShift_qH_add
import Theorems.hex_aa.hex_fc.Thm_GlobalTheory_ThetaShift_wPh_shift
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_cd.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_U
import Theorems.hex_e6.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_smul
import Theorems.hex_03.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_cf_int
import Theorems.hex_fd.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_fix_eq
import Theorems.hex_08.hex_3c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_neg_one_zpow_congr
import Theorems.hex_ac.hex_70.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_sqrt_d_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_78.hex_6d.Thm_Formalism_MainNotions_UnusedSlot33_HK_sqrt_d_pos
import Theorems.hex_e2.hex_c8.Thm_GlobalTheory_GalTheta_U_U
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership
open GlobalTheory GlobalTheory.ThetaShift
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.ThetaShift
theorem _root_.solution : ∀ (D : D7) (T : Tor D) (N N' : ℕ) (Λ : AddSubgroup (VC D N N')) (p : ℕ), p.Prime → Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.IO.HfInt T Λ → ∀ G ∈ ThSp D T Λ, ∀ x w : VC D N N', w ∈ Λ → (∃ k : ℕ, p ^ k • x ∈ Λ) → (∃ a b : ℤ, Even (a - b) ∧ Hf D T x w = (((a : ℝ) / Real.sqrt D.host.d : ℝ) : ℂ) + (b : ℂ) * Complex.I) → Wop D T p (x + w) G = Wop D T p x G := by
  intro D T N N' Λ p hp hI G hG x w hw ⟨k, hk⟩ ⟨a, b, hab, h⟩
  have hs := sqrt_d_pos D
  obtain ⟨m, hm, hal⟩ := qH_int T hI hw
  obtain ⟨M, hM, -⟩ := qH_int T hI hk
  have hM' : (p : ℝ) ^ (k * 2) * qH D T x = M := by
    rw [← hM, qH_nsmul, pow_mul]
    push_cast
    ring
  have hre : (Hf D T x w).re = a / Real.sqrt D.host.d := by rw [h]; simp
  have him : (Hf D T x w).im = b := by rw [h]; simp
  have hq : qH D T (x + w) = qH D T x + ((m + a : ℤ) : ℝ) := by
    rw [qH_add, hm, hre]
    push_cast
    field_simp
    ring
  have hph := wPh_shift T hp hM' hq
  funext z
  have hU : U D T x G z = al D T w * cf T x w * U D T (x + w) G z := by
    conv_lhs => rw [← fix_eq T hG hw]
    rw [U_smul, U_U]; ring
  have hsgn : (-1 : ℂ) ^ (m + a) = (-1 : ℂ) ^ m * (-1 : ℂ) ^ (-b) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    apply neg_one_zpow_congr
    have : m + a - (m + -b) = (a - b) + 2 * b := by ring
    rw [this]
    exact hab.add (even_two_mul b)
  unfold Wop
  rw [hU, hph, hal, cf_int T x w b him, hsgn]
  ring
end GlobalTheory.ThetaShift
