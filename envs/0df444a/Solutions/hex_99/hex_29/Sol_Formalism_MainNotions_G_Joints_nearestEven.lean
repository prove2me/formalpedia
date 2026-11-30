-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.nearestEven
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:27:55.611737+00:00
-- url     : https://prove2.me/submissions/c76b5eee-fdf8-48bd-bd9d-5d9b71729f31

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_b4.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_DefsInst
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Theorems.hex_35.hex_7c.Thm_Formalism_MainNotions_G_Joints_posAdd_iff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
open Formalism.MainNotions.G MvPolynomial
open Formalism.MainNotions.G Formalism.BasicNotions
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution {n' : ℕ} (TT : Finset (Fin n')) (y : Fin n') (hy : ¬ IsTypeV y)
    (hE : ∃ x ∈ TT, IsTypeV x) :
    dMinus TT y ≠ 0 ∧ Formalism.MainNotions.flipOneThree.dPrev TT y = dMinus TT y ∧
      Formalism.MainNotions.flipOneThree.yPrev TT y = posAdd y (n' - dMinus TT y) := by
  classical
  have hyl := y.isLt
  obtain ⟨x0, hx0, hx0e⟩ := hE
  have hx0l := x0.isLt
  have hS : ∃ d : ℕ, 0 < d ∧ d ≤ n' ∧ posAdd y (n' - d) ∈ TT ∧ IsTypeV (posAdd y (n' - d)) := by
    set d0 := (y.val + n' - x0.val) % n' with hd0
    have hne : x0 ≠ y := fun h => hy (h ▸ hx0e)
    have hd0pos : 0 < d0 := by
      rcases Nat.eq_zero_or_pos d0 with h | h
      · exfalso; apply hne
        have hdm := Nat.div_add_mod (y.val + n' - x0.val) n'
        have hq : (y.val + n' - x0.val) / n' < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
        rw [← hd0, h] at hdm
        interval_cases hqv : (y.val + n' - x0.val) / n' <;> (apply Fin.ext; omega)
      · exact h
    have hd0lt : d0 < n' := Nat.mod_lt _ (by omega)
    refine ⟨d0, hd0pos, hd0lt.le, ?_⟩
    have hpx : posAdd x0 d0 = y := by
      apply Fin.ext
      simp only [posAdd, hd0]
      rw [Nat.add_mod_mod]
      have : x0.val + (y.val + n' - x0.val) = y.val + n' := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hyl]
    have := (posAdd_iff x0 y d0 hd0pos hd0lt.le).1 hpx
    rw [this]; exact ⟨hx0, hx0e⟩
  have hdM : dMinus TT y = Nat.find hS := by unfold dMinus; rw [dif_pos hS]
  obtain ⟨hm1, hmn, hmT, hmV⟩ := Nat.find_spec hS
  have hmlt : Nat.find hS < n' := by
    rcases lt_or_eq_of_le hmn with h | h
    · exact h
    · exfalso
      rw [h, Nat.sub_self] at hmV
      apply hy
      have : posAdd y 0 = y := by apply Fin.ext; simp [posAdd, Nat.mod_eq_of_lt hyl]
      rwa [this] at hmV
  have hmem : Nat.find hS ∈ {d : ℕ | 1 ≤ d ∧ ∃ x ∈ TT, IsTypeV x ∧ posAdd x d = y} :=
    ⟨hm1, _, hmT, hmV, (posAdd_iff _ y _ hm1 hmn).2 rfl⟩
  have hP : Formalism.MainNotions.flipOneThree.dPrev TT y = Nat.find hS := by
    unfold Formalism.MainNotions.flipOneThree.dPrev
    apply le_antisymm (Nat.sInf_le hmem)
    have hne : ({d : ℕ | 1 ≤ d ∧ ∃ x ∈ TT, IsTypeV x ∧ posAdd x d = y} : Set ℕ).Nonempty := ⟨_, hmem⟩
    obtain ⟨h1, x, hxT, hxV, hxy⟩ := Nat.sInf_mem hne
    by_contra hlt
    push Not at hlt
    have hle : sInf {d : ℕ | 1 ≤ d ∧ ∃ x ∈ TT, IsTypeV x ∧ posAdd x d = y} ≤ n' := by omega
    have hx := (posAdd_iff x y _ h1 hle).1 hxy
    have := Nat.find_min' hS ⟨h1, hle, hx ▸ hxT, hx ▸ hxV⟩
    omega
  refine ⟨by rw [hdM]; omega, by rw [hP, hdM], ?_⟩
  rw [hdM]
  apply Fin.ext
  show (y.val + (n' - Formalism.MainNotions.flipOneThree.dPrev TT y % n')) % n' = (posAdd y (n' - Nat.find hS)).val
  rw [hP, Nat.mod_eq_of_lt hmlt]
  rfl
end Formalism.MainNotions.G.Joints
