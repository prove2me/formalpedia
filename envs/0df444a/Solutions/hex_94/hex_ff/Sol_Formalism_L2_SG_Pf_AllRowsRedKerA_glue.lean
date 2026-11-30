-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsRedKerA.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:17.321465+00:00
-- url     : https://prove2.me/submissions/69fbf096-2d9c-4238-ba6e-a4102856229d

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Theorems.hex_94.hex_58.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_smul_right
import Theorems.hex_a9.hex_fe.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_wLat0_right
import Theorems.hex_c4.hex_52.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_mem_span_of_all
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_49.Thm_Formalism_L2_SG_Pf_RedBasicsPf_inter
import Theorems.hex_c5.hex_db.Thm_Formalism_L2_SG_Pf_RedBasicsPf_smul_mem
import Theorems.hex_5b.hex_d2.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_sub_mv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b1.hex_de.Thm_PIW_AdelClassFin_DictGen_iv_mem
import Theorems.hex_66.hex_23.Thm_PIW_AdelClassFin_lattice_dense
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
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.AllRowsRedKerA
theorem _root_.solution {p : ℕ} (hp : p.Prime)
    (hun : ∀ P : Ideal (𝓞 I.E), P.IsMaximal → (p : 𝓞 I.E) ∈ P → (p : 𝓞 I.E) ∉ P ^ 2) {x : I.Gf}
    (hx : x ∈ I.Kset)
    (h : ∀ w : HeightOneSpectrum (𝓞 I.E), (p : 𝓞 I.E) ∈ w.asIdeal → ∀ y ∈ I.Lf, (I.fmat x - 1) *ᵥ y ∈ Lq I w) :
    x ∈ I.Kg p := by
  refine ⟨hx, fun y hy => ?_⟩
  have hz : (I.fmat x - 1) *ᵥ y ∈ I.Lf := K_sub_mv I hx hy
  obtain ⟨l, hl, z', hz', he⟩ := lattice_dense I p hp.pos _ hz
  have hpE : (p : I.E ⊗[I.F] Af I.F) = Formalism.UG.inclE (F := I.F) (Af I.F) (((p : 𝓞 I.E)) : I.E) := by simp
  have hlw : ∀ w : HeightOneSpectrum (𝓞 I.E), (p : 𝓞 I.E) ∈ w.asIdeal → l ∈ wLat0 I w := by
    intro w hw
    refine inter I w ?_
    have e : iv I l = (I.fmat x - 1) *ᵥ y - (p : I.E ⊗[I.F] Af I.F) • z' := by rw [he]; abel
    rw [e]
    refine sub_mem (h w hw y hy) ?_
    rw [hpE]
    exact smul_mem I w hw hz'
  have hdiv : ∀ u ∈ I.L, ∃ o : 𝓞 I.E, Formalism.UG.hform (starRingEnd I.E) I.J u l = ((p * o : 𝓞 I.E) : I.E) := by
    intro u hu
    obtain ⟨o, ho⟩ := (I.L_dual l).1 hl u hu
    have hall : ∀ P : Ideal (𝓞 I.E), P.IsMaximal → (p : 𝓞 I.E) ∈ P → o ∈ P := by
      intro P hPm hpP
      let w : HeightOneSpectrum (𝓞 I.E) := ⟨P, hPm.isPrime, fun hb => by
        rw [hb] at hpP
        exact (by exact_mod_cast hp.ne_zero : ((p : ℕ) : 𝓞 I.E) ≠ 0) ((Submodule.mem_bot _).1 hpP)⟩
      obtain ⟨c, hc, e⟩ := hform_wLat0_right I (hlw w hpP) hu
      have : o = c := RingOfIntegers.ext (by rw [← e]; exact ho)
      rw [this]; exact hc
    obtain ⟨o', ho'⟩ := Ideal.mem_span_singleton'.1 (mem_span_of_all hp hun hall)
    exact ⟨o', by rw [← ho, ← ho', mul_comm]⟩
  have hpE0 : ((p : ℕ) : I.E) ≠ 0 := by exact_mod_cast hp.ne_zero
  set l' : Fin I.n → I.E := ((p : I.E))⁻¹ • l
  have hl' : l' ∈ I.L := by
    refine (I.L_dual l').2 fun u hu => ?_
    obtain ⟨o', ho'⟩ := hdiv u hu
    refine ⟨o', ?_⟩
    rw [hform_smul_right, ho']
    push_cast
    field_simp
  have hll : l = (p : I.E) • l' := by simp only [l', smul_smul, mul_inv_cancel₀ hpE0, one_smul]
  refine ⟨iv I l' + z', add_mem (DictLat.iv_mem I hl') hz', ?_⟩
  rw [he, hll, DictLat.iv_smulE, smul_add]
  congr 1
end Formalism.L2.SG.Pf.AllRowsRedKerA
