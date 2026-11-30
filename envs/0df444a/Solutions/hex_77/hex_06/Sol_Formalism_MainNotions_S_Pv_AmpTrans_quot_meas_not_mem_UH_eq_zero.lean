-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpTrans.quot_meas_not_mem_UH_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:09:51.36695+00:00
-- url     : https://prove2.me/submissions/73dd6c95-8634-4ad1-b1d9-08df57db6b10

import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpTrans
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpTrans
theorem _root_.solution {μG μS ν : Measure (Mt k r)} (hG : IsHaarOn (UH (Hpk k r)) μG) (hS0 : μS ≠ 0)
    (hSc : μS {x | Matrix.of x ∉ UH (Hpk k r)} = 0) (hq : IsQuotMeas μG μS ν) :
    ν {x | Matrix.of x ∉ UH (Hpk k r)} = 0 := by
  have hA : MeasurableSet {x : Mt k r | Matrix.of x ∈ UH (Hpk k r)} := by
    have hc : IsClosed {x : Mt k r | (Matrix.of x)ᴴ * Hpk k r * Matrix.of x = Hpk k r} := by
      apply isClosed_eq
      · exact ((Continuous.matrix_conjTranspose continuous_id).matrix_mul continuous_const).matrix_mul continuous_id
      · exact continuous_const
    exact hc.measurableSet
  have hN : MeasurableSet {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)} := hA.compl
  have hint := hq ({x : Mt k r | Matrix.of x ∉ UH (Hpk k r)}.indicator 1) (measurable_one.indicator hN)
  rw [lintegral_indicator_one hN, hG.2.2.1] at hint
  have hmass : μS Set.univ ≠ 0 := fun h => hS0 (Measure.measure_univ_eq_zero.mp h)
  have hSc' : μS {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)}ᶜ = 0 := hSc
  have hlow : ∀ x ∈ {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)}, μS Set.univ ≤
      ∫⁻ s, {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)}.indicator 1 (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS := by
    intro x hx
    have hsub : ∀ s ∈ {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)},
        (fun i j => (Matrix.of s * Matrix.of x) i j) ∈ {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)} := by
      intro s hs hsx
      apply hx
      have e1 : (Matrix.of s * Matrix.of x)ᴴ * Hpk k r * (Matrix.of s * Matrix.of x) = Hpk k r := hsx
      have e2 : (Matrix.of s)ᴴ * Hpk k r * Matrix.of s = Hpk k r := hs
      show (Matrix.of x)ᴴ * Hpk k r * Matrix.of x = Hpk k r
      calc (Matrix.of x)ᴴ * Hpk k r * Matrix.of x
          = (Matrix.of x)ᴴ * ((Matrix.of s)ᴴ * Hpk k r * Matrix.of s) * Matrix.of x := by rw [e2]
        _ = (Matrix.of s * Matrix.of x)ᴴ * Hpk k r * (Matrix.of s * Matrix.of x) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Hpk k r := e1
    calc μS Set.univ = μS ({s : Mt k r | Matrix.of s ∈ UH (Hpk k r)} ∪ {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)}ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ μS {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)} + μS {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)}ᶜ :=
          measure_union_le _ _
      _ = μS {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)} := by rw [hSc', add_zero]
      _ = ∫⁻ s, {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)}.indicator 1 s ∂μS := (lintegral_indicator_one hA).symm
      _ ≤ _ := lintegral_mono (fun s => by
            by_cases hs : s ∈ {s : Mt k r | Matrix.of s ∈ UH (Hpk k r)}
            · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub s hs)]; exact le_rfl
            · rw [Set.indicator_of_notMem hs]; exact zero_le)
  have hge : μS Set.univ * ν {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)} ≤
      ∫⁻ x, ∫⁻ s, {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)}.indicator 1
        (fun i j => (Matrix.of s * Matrix.of x) i j) ∂μS ∂ν := by
    rw [← lintegral_indicator_const hN]
    exact lintegral_mono (fun x => by
      by_cases hx : x ∈ {x : Mt k r | Matrix.of x ∉ UH (Hpk k r)}
      · rw [Set.indicator_of_mem hx]; exact hlow x hx
      · rw [Set.indicator_of_notMem hx]; exact zero_le)
  rw [← hint] at hge
  rcases mul_eq_zero.mp (le_zero_iff.mp hge) with h | h
  · exact absurd h hmass
  · exact h
end Formalism.MainNotions.S.Pv.AmpTrans
