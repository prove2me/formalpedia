-- Prove2me | solution 1 for GlobalTheory.BiextInhab.exists_integral_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:41:09.050764+00:00
-- url     : https://prove2.me/submissions/751386a0-17f1-403f-8a3e-5b3217515ee9

import Mathlib
import Definitions.hex_e5.hex_9b.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_SolveV
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_b1.hex_12.Def_Formalism_LocalRingCardinality_DataJet
import Definitions.hex_c3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormPowDivFactorialLe
import Theorems.hex_da.hex_0e.Thm_GlobalTheory_BiextInhab_map_laK
import Theorems.hex_e0.hex_ff.Thm_GlobalTheory_BiextInhab_laK_funEq
import Theorems.hex_46.hex_2a.Thm_GlobalTheory_BiextInhab_integral_map
import Theorems.hex_62.hex_88.Thm_GlobalTheory_BiextInhab_integral_of_funEq
import Theorems.hex_ff.hex_10.Thm_GlobalTheory_BiextInhab_algebraMap_mem_Wp
import Theorems.hex_9a.hex_53.Thm_GlobalTheory_BiextInhab_mem_serW
import Theorems.hex_73.hex_cf.Thm_Formalism_FG_solve_exists_vector
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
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
open GlobalTheory GlobalTheory.BiextInhab
open MvPowerSeries Formalism.FG.SolveVAux
open GlobalTheory.ThStr Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta
variable {l : ℕ} [hl : Fact l.Prime] {d : ℕ}
variable [NeZero d]
namespace GlobalTheory.BiextInhab
theorem _root_.solution (a b : ZMod d → ℕ) (ha : ∀ s, a (s - 2) = a s) (hb : ∀ s, b (s - 2) = b s) :
    ∃ T : ZMod d → MvPowerSeries (Bool × ZMod d) ℂ_[l], (∀ s, constantCoeff (T s) = 0) ∧ (∀ s, T s ∈ serW l _) ∧
      ∀ s, subst T (laK ℂ_[l] l d s) = a s • laAt (fun r => (false, r)) s + b s • laAt (fun r => (true, r)) s := by
  have hq : l ^ 2 ≠ 0 := pow_ne_zero 2 hl.out.ne_zero
  have hf := laK_idMod2 (K := ℚ_[l]) (d := d) hl.out
  have hX : ∀ c : Bool, ∀ r : ZMod d, constantCoeff (X (c, r) : MvPowerSeries (Bool × ZMod d) ℚ_[l]) = 0 := by simp
  have hXs := fun c => hasSubst_of_constantCoeff_zero (hX c)
  let z : Bool → ZMod d → MvPowerSeries (Bool × ZMod d) ℚ_[l] := fun c s =>
    subst (fun r : ZMod d => (X (c, r) : MvPowerSeries (Bool × ZMod d) ℚ_[l])) (laK ℚ_[l] l d s)
  have hz0 : ∀ c s, constantCoeff (z c s) = 0 := fun c s =>
    constantCoeff_subst_eq_zero (hXs c) (hX c) (hf.1 s)
  have hz : ∀ c s, z c s = X (c, s) + (l : ℚ_[l])⁻¹ • expand (l ^ 2) hq (z c (s - 2)) := by
    intro c s
    simp only [z]
    rw [laK_funEq hl.out s, subst_add (hXs c), subst_X (hXs c), subst_smul (hXs c), expand_subst _ _ (hXs c),
      expand, substAlgHom_apply, subst_comp_subst_apply (HasSubst.X_pow hq) (hXs c)]
    simp only [subst_pow (hXs c), subst_X (hXs c), expand_X]
  obtain ⟨T, hT0, hT⟩ := Formalism.FG.solve_exists_vector ℚ_[l] (ZMod d) (Bool × ZMod d) (laK ℚ_[l] l d)
    (fun s => a s • z false s + b s • z true s) hf (fun s => by simp [hz0])
  have hint := integral_of_funEq hT0 (fun j => by
    have e : subst T (laK ℚ_[l] l d j) - (l : ℚ_[l])⁻¹ • expand (l ^ 2) hq (subst T (laK ℚ_[l] l d (j - 2))) =
        map PadicInt.Coe.ringHom (a j • X (false, j) + b j • X (true, j)) := by
      rw [hT, hT, ha, hb, hz false j, hz true j]
      simp only [map_add, map_nsmul, map_X]
      module
    rw [e]
    exact integral_map _)
  refine ⟨fun s => map (algebraMap ℚ_[l] ℂ_[l]) (T s), fun s => by simp [hT0], fun s => mem_serW.2 fun n => ?_, fun s => ?_⟩
  · rw [coeff_map]
    exact algebraMap_mem_Wp (hint s n)
  · rw [← map_laK (algebraMap ℚ_[l] ℂ_[l]), ← map_subst (hasSubst_of_constantCoeff_zero hT0), hT]
    simp only [map_add, map_nsmul, z, map_subst (hXs _), map_laK, map_X]
    rfl
end GlobalTheory.BiextInhab
