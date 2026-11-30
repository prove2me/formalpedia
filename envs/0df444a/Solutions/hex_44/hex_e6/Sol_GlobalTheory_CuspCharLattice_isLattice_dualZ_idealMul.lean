-- Prove2me | solution 1 for GlobalTheory.CuspCharLattice.isLattice_dualZ_idealMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:22:52.291691+00:00
-- url     : https://prove2.me/submissions/bc02cf33-51d0-4708-a27f-90b9e6b0b19d

import Mathlib
import Definitions.hex_27.hex_26.Def_Formalism_SharpRestriction_Divisibility_WeightFamilies
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Definitions.hex_62.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsLatticeDualZIdealMul
import Theorems.hex_5a.hex_7c.Thm_GlobalTheory_CuspCharLattice_exists_den
import Theorems.hex_77.hex_c9.Thm_GlobalTheory_CuspCharLattice_isLattice_dualZ
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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
open NumberField Matrix Formalism.BasicNotions GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open GlobalTheory GlobalTheory.CuspCharLattice
variable {R : Ranks} {H : Host R} {n : ℕ}
namespace GlobalTheory.CuspCharLattice
theorem _root_.solution (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 H.E)) H.E) (h𝔞 : 𝔞 ≠ 0)
    (N : Submodule (𝓞 H.E) (V H n)) (hN : N.FG)
    (hs : ∀ v : V H n, ∃ d : 𝓞 H.E, d ≠ 0 ∧ d • v ∈ N) :
    Submodule.IsLattice H.E (dualZ (idealMul 𝔞 N)) := by
  classical
  refine isLattice_dualZ _ (fun i => ?_) ?_
  · obtain ⟨a, ha, ha0⟩ : ∃ a ∈ 𝔞, a ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact h𝔞 (FractionalIdeal.eq_zero_iff.2 hc)
    obtain ⟨d, hd, hv⟩ := hs (Pi.single i 1)
    have hd' : algebraMap (𝓞 H.E) H.E d ≠ 0 := by simpa using hd
    refine ⟨a * algebraMap (𝓞 H.E) H.E d, mul_ne_zero ha0 hd',
      Submodule.subset_span ⟨a, ha, _, hv, ?_⟩⟩
    rw [← Pi.single_smul, ← Pi.single_smul, Algebra.smul_def d, mul_one, smul_eq_mul]
  · obtain ⟨d, hd, h⟩ := exists_den hN
    obtain ⟨e, he, hA⟩ := 𝔞.isFractional
    refine ⟨e * d, mul_ne_zero (nonZeroDivisors.ne_zero he) hd, fun x hx i => ?_⟩
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, v, hv, rfl⟩ := hy
      obtain ⟨b, hb⟩ := hA a ha
      obtain ⟨b', hb'⟩ := Submodule.mem_one.1 (h v hv i)
      refine Submodule.mem_one.2 ⟨b * b', ?_⟩
      rw [map_mul, hb, hb', Pi.smul_apply, smul_eq_mul, smul_mul_smul_comm]
    | zero => simp
    | add y z _ _ hy hz => rw [Pi.add_apply, smul_add]; exact add_mem hy hz
    | smul a y _ hy => rw [Pi.smul_apply, smul_comm]; exact Submodule.smul_mem _ _ hy
end GlobalTheory.CuspCharLattice
