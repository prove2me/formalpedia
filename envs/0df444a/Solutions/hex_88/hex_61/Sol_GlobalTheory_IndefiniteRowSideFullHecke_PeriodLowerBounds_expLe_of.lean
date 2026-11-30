-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds.expLe_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:45:47.896629+00:00
-- url     : https://prove2.me/submissions/4b95e0c4-bb2f-4112-be50-cd44e5965db6

import Mathlib
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_3f.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_PeriodLowerBounds
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLowerBounds_T_ne_g
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G NumberField IsDedekindDomain
open scoped BigOperators
namespace GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
theorem _root_.solution {D : D7} {L : SizeData₂ D} {X : ErrX D} {lev : LevelData D} {K : Consts} {c : ErrC} {C1 : ℝ}
    (hF : L.FDef) (hE : ErrDefs D L X lev K c) (hC : 2 * C1 ≤ c.g) : ExpLe L X C1 := by
  intro i w hw u
  have hT : D.what₂.places.resChar w ≠ (D.mem u).A.T := hw ▸ T_ne_g X u i
  have hmem : D.what₂.places.resChar w ∈ ({D.host.g 0, D.host.g 1} : Finset ℕ) := by
    rw [hw]; fin_cases i <;> simp
  have hterm : ∀ j ∈ SizeData₂.lifts D, L.gainD j w + L.F j w - L.E u j w ≤
      -vNN X i u j w - c.g * (D.R.f : ℝ) * (Nm D ^ 2 + (D.R.m : ℝ) ^ 2 * L.etaSz) := by
    intro j hj
    have h1 : L.gainD j w = 0 := by
      unfold SizeData₂.gainD; rw [L.gain_g j w hmem]; simp
    have h2 : L.F j w = FTypeG D j := by
      rw [hF j hj w]; unfold Fval FvalP SizeData₂.gTypes; rw [if_pos hmem]
    have h3 : EatG L X c i u j w ≤ L.E u j w := by
      rw [hE.edef u j hj w]
      unfold Eval
      simp only [if_neg hT]
      have h0 : (0 : ℝ) ≤ (padicValNat (D.what₂.places.resChar w) (D.mem u).C.DGam : ℝ) := Nat.cast_nonneg _
      fin_cases i
      · rw [if_pos (by simpa using hw)]; simpa using h0
      · rw [if_neg (by rw [hw]; exact fun h => D.host.g_ne h.symm), if_pos (by simpa using hw)]; simpa using h0
    unfold EatG at h3
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const]
  unfold perBound Nm
  have hcard : (SizeData₂.lifts D).card = D.R.m := by simp [SizeData₂.lifts]
  rw [hcard, nsmul_eq_mul]
  have htN : (D.R.t : ℝ) ≤ (D.R.N D.R.m : ℝ) := by
    have := D.R.two_le_m
    exact_mod_cast (by unfold Ranks.N; nlinarith : D.R.t ≤ D.R.N D.R.m)
  have hg : (10 : ℝ) ≤ c.g := hE.large.2.2
  have he := L.etaSz_pos
  set N : ℝ := (D.R.N D.R.m : ℝ)
  set t : ℝ := (D.R.t : ℝ)
  set m : ℝ := (D.R.m : ℝ)
  set f : ℝ := (D.R.f : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have ht : 0 ≤ t := Nat.cast_nonneg _
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hf : 0 ≤ f := Nat.cast_nonneg _
  have hA : 0 ≤ f * (m * N * (N + t) + m ^ 3 * L.etaSz) := by positivity
  have hB : f * (m * N * (N + t) + m ^ 3 * L.etaSz) ≤ 2 * (m * (f * (N ^ 2 + m ^ 2 * L.etaSz))) := by
    have a1 : 0 ≤ f * m * N * (N - t) := by have := sub_nonneg.2 htN; positivity
    have a2 : 0 ≤ f * m ^ 3 * L.etaSz := by positivity
    nlinarith
  have h1 : C1 * (f * (m * N * (N + t) + m ^ 3 * L.etaSz)) ≤ c.g / 2 * (f * (m * N * (N + t) + m ^ 3 * L.etaSz)) :=
    mul_le_mul_of_nonneg_right (by linarith) hA
  have h2 := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ c.g / 2)
  nlinarith
end GlobalTheory.IndefiniteRowSideFullHecke.PeriodLowerBounds
