-- Prove2me | solution 1 for Formalism.L2.Ker.twisted_decomposition_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:30:08.720178+00:00
-- url     : https://prove2.me/submissions/2b0eede9-8ff3-4feb-b191-1b34184bb207

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Theorems.hex_30.hex_e0.Thm_Formalism_L2_Ker_rf_B_iff
import Theorems.hex_75.hex_10.Thm_Formalism_L2_Ker_rf_A_iff
import Theorems.hex_ee.hex_69.Thm_Formalism_L2_Ker_rf_of_inv
import Theorems.hex_03.hex_f8.Thm_Formalism_L2_Ker_rf_smul_dvd
import Theorems.hex_5d.hex_2b.Thm_Formalism_L2_Ker_rf_loc_div
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_87.hex_66.Thm_Formalism_L2_Ker_exists_idem
import Theorems.hex_50.hex_81.Thm_Formalism_L2_Ker_expS_eq_neg_one
import Theorems.hex_e4.hex_a9.Thm_Formalism_L2_Ker_expS_eq_one
import Theorems.hex_7e.hex_e7.Thm_Formalism_L2_Ker_nat_smul_mem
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]
namespace Formalism.L2.Ker
theorem _root_.solution (SS : Finset (HeightOneSpectrum (𝓞 E))) (hSS : ∀ P ∈ SS, conjPrime₂ P ∉ SS) (M : Submodule (𝓞 E) W) {c D : ℕ} (hc : 0 < c) (hD : 0 < D)
    (hcD : c ∣ D) {y : W} (hy : y ∈ twist₂ M c (expS SS)) :
    ∃ a b : W, a ∈ twist₂ M D (fun Q => -expS SS Q) ∧ a ∈ twist₂ M c (expS SS) ∧ b ∈ twist₂ M D (expS SS) ∧ b ∈ twist₂ M c (expS SS) ∧ a + b = y := by
  obtain ⟨ε, h1, h2⟩ := exists_idem SS hSS (c * D) (Nat.mul_pos hc hD)
  have hcE : (c : E) ≠ 0 := by exact_mod_cast hc.ne'
  have hDE : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨ε • y, (1 - ε) • y, ?_, Submodule.smul_mem _ ε hy, ?_, Submodule.smul_mem _ (1 - ε) hy, by rw [← add_smul]; simp⟩
  · have hy' := (rf_B_iff SS M c y).1 hy
    rw [rf_A_iff]
    intro Q
    refine ⟨fun h => ?_, fun h => Submodule.smul_mem _ ε ((hy' Q).2.1 h), fun h => ?_⟩
    · exact nat_smul_mem _ D (Submodule.smul_mem _ ε (rf_of_inv _ hc ((hy' Q).1 h)))
    · obtain ⟨t, ht, hd⟩ := h2 Q (expS_eq_neg_one SS Q (by rw [h]; rfl))
      have h3 := rf_loc_div M Q (Nat.mul_pos hc hD) ht hd ((hy' Q).2.2 h)
      have e : ((c * D : ℕ) : E)⁻¹ • (ε • ((c : E) • y)) = (D : E)⁻¹ • (ε • y) := by
        rw [← IsScalarTower.algebraMap_smul E ε, ← IsScalarTower.algebraMap_smul E ε y, smul_smul, smul_smul, smul_smul]
        congr 1
        push_cast
        field_simp
      rwa [e] at h3
  · have hy' := (rf_B_iff SS M c y).1 hy
    rw [rf_B_iff]
    intro Q
    refine ⟨fun h => ?_, fun h => Submodule.smul_mem _ (1 - ε) ((hy' Q).2.1 h), fun h => ?_⟩
    · obtain ⟨t, ht, hd⟩ := h1 Q (expS_eq_one SS Q h)
      have h3 : (D : 𝓞 E) ∣ ((c * D : ℕ) : 𝓞 E) := by push_cast; exact Dvd.intro_left _ rfl
      exact rf_loc_div M Q hD ht (h3.trans hd) (rf_of_inv _ hc ((hy' Q).1 h))
    · have h3 := Submodule.smul_mem _ (1 - ε) (rf_smul_dvd _ hcD ((hy' Q).2.2 h))
      rwa [smul_comm] at h3
end Formalism.L2.Ker
