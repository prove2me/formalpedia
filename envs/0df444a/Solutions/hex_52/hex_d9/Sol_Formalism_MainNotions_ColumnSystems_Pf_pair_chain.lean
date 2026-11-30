-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.pair_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:23:29.491056+00:00
-- url     : https://prove2.me/submissions/329a8e50-e286-40c2-b60e-cdad53f91037

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
import Theorems.hex_85.hex_93.Thm_Formalism_MainNotions_ColumnSystems_Pf_inter_strip
import Theorems.hex_1c.hex_fd.Thm_Formalism_MainNotions_ColumnSystems_Pf_chain_first_tail
import Theorems.hex_c1.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_finPos_eq
import Theorems.hex_ce.hex_cb.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairChain_lt
import Theorems.hex_13.hex_1c.Thm_Formalism_MainNotions_ColumnSystems_Pf_pairChain_last
import Theorems.hex_1b.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_pair_top
import Theorems.hex_96.hex_75.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_pair
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c3.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_jE_S
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_ColumnSystems_Pf_levE
import Theorems.hex_b1.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_levU
import Theorems.hex_ed.hex_c2.Thm_Formalism_MainNotions_ColumnSystems_Pf_levW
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (p : ℕ) {s r : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (aPlus : ℕ) (m : ℝ)
    (rz ry : Fin s → Fin (r + 1) → ℕ) (A : ℕ) (mu : Fin (2 * s + 1 + 1) → Fin (r + 1) → ℤ) (lam : Fin r → ℤ) (jp : ℕ)
    (hP : IsPair A (fun i => coarseA p S (digitBlock rz ry) i) (fun i => coarseC p S aTop (digitBlock rz ry) i) mu lam) :
    IsChain ((blockData p S aTop aPlus m
        (pairBlock S rz ry (fun i => coarseA p S (digitBlock rz ry) i) mu lam jp)).lettersAt
        (pairLevel S (fun i => coarseA p S (digitBlock rz ry) i) mu) jp) (pairChain mu lam) := by
  set Ai : Fin s → ℕ := fun i => coarseA p S (digitBlock rz ry) i with hAi
  set Ci : Fin s → ℕ := fun i => coarseC p S aTop (digitBlock rz ry) i with hCi
  have hU : Strip (pairChain mu lam ⟨2 * s + 1, by omega⟩) (pairChain mu lam ⟨2 * s, by omega⟩)
      (((blockData p S aTop aPlus m (pairBlock S rz ry Ai mu lam jp)).lettersAt (pairLevel S Ai mu) jp).deg
        ⟨2 * s, by omega⟩) := by
    rw [levU, pairChain_last, pairChain_lt mu lam (2 * s) (by omega)]
    have h1 := (inter_strip hP.2).1
    have e : (pairBlock S rz ry Ai mu lam jp).oPlus - jp =
        (∑ t, lam t - ∑ t : Fin r, mu (Fin.last _) t.succ).toNat := by
      show (pairD mu lam).toNat + jp - jp = _
      rw [Nat.add_sub_cancel]
      unfold pairD pairTail
      rw [finPos_eq (2 * s + 1) (2 * s + 1) (by omega)]
      rfl
    rw [e]
    exact h1
  have hW : ∀ i : Fin s, Strip (pairChain mu lam ⟨2 * i.val + 1, by omega⟩) (pairChain mu lam ⟨2 * i.val, by omega⟩)
      (((blockData p S aTop aPlus m (pairBlock S rz ry Ai mu lam jp)).lettersAt (pairLevel S Ai mu) jp).deg
        ⟨2 * i.val, by omega⟩) := by
    intro i
    obtain ⟨t1, t2, t3, t4, t5, t6, -, -⟩ := pair_top hP.1 i
    have n3 := Int.toNat_of_nonneg t3
    have n5 := Int.toNat_of_nonneg t5
    have eO : pairO mu Ai i = pairW mu i.val + pairSg mu Ai i := by unfold pairSg; ring
    rw [levW, pairChain_lt mu lam (2 * i.val + 1) (by have := i.2; omega),
      pairChain_lt mu lam (2 * i.val) (by have := i.2; omega)]
    have e : (if i.val < S.sigma then (pairBlock S rz ry Ai mu lam jp).w i else (pairBlock S rz ry Ai mu lam jp).o i) -
        jE S (pairLevel S Ai mu) i.val = (pairW mu i.val).toNat := by
      by_cases hσ : i.val < S.sigma
      · rw [if_pos hσ, jE_S S _ hσ, Nat.sub_zero]
        show (if i.val < S.sigma then (pairW mu i.val).toNat else 0) = _
        rw [if_pos hσ]
      · rw [if_neg hσ, jE_pair S Ai mu i (by omega)]
        show (if i.val < S.sigma then 0 else (pairO mu Ai i).toNat) - _ = _
        rw [if_neg hσ]
        have := Int.toNat_of_nonneg (show 0 ≤ pairO mu Ai i by rw [eO]; omega)
        omega
    rw [e]
    exact t1
  have hE : ∀ i : Fin s, Strip (pairChain mu lam ⟨2 * i.val + 1, by omega⟩) (pairChain mu lam ⟨2 * i.val + 2, by omega⟩)
      (((blockData p S aTop aPlus m (pairBlock S rz ry Ai mu lam jp)).lettersAt (pairLevel S Ai mu) jp).deg
        ⟨2 * i.val + 1, by omega⟩) := by
    intro i
    obtain ⟨t1, t2, t3, t4, t5, t6, -, -⟩ := pair_top hP.1 i
    rw [levE, pairChain_lt mu lam (2 * i.val + 1) (by have := i.2; omega),
      pairChain_lt mu lam (2 * i.val + 2) (by have := i.2; omega)]
    have e : (if i.val < S.sigma then coarseC p S aTop (pairBlock S rz ry Ai mu lam jp) i -
          (pairBlock S rz ry Ai mu lam jp).sg i else coarseC p S aTop (pairBlock S rz ry Ai mu lam jp) i) -
        jE S (pairLevel S Ai mu) i.val = Ci i - (pairSg mu Ai i).toNat := by
      have hcc : coarseC p S aTop (pairBlock S rz ry Ai mu lam jp) i = Ci i := rfl
      by_cases hσ : i.val < S.sigma
      · rw [if_pos hσ, jE_S S _ hσ, Nat.sub_zero, hcc]
        show Ci i - (if i.val < S.sigma then (pairSg mu Ai i).toNat else 0) = _
        rw [if_pos hσ]
      · rw [if_neg hσ, jE_pair S Ai mu i (by omega), hcc]
    rw [e]
    exact t2
  constructor
  · funext t
    show pairChain mu lam ⟨0, by omega⟩ t = 0
    rw [pairChain_lt mu lam 0 (by omega)]
    exact chain_first_tail (N := 2 * s) hP.1 (by simp [kLetters]) t
  · rintro ⟨xv, hxv⟩
    obtain ⟨i, rfl | rfl⟩ : ∃ i, xv = 2 * i ∨ xv = 2 * i + 1 := ⟨xv / 2, by omega⟩
    · rw [if_pos (by show decide ((2 * i) % 2 = 0) = true; exact decide_eq_true (by omega))]
      by_cases hi : i = s
      · subst hi
        exact hU
      · exact hW ⟨i, by omega⟩
    · rw [if_neg (by
        show ¬ decide ((2 * i + 1) % 2 = 0) = true
        intro hh
        have := of_decide_eq_true hh
        omega)]
      exact hE ⟨i, by omega⟩
end Formalism.MainNotions.ColumnSystems.Pf
