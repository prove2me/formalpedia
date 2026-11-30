-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_det_ind_aaea6a3088d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:19:46.731681+00:00
-- url     : https://prove2.me/submissions/de7d021a-c9aa-4668-934c-4d82f064f2d3

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_56.hex_61.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowV
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.BasicNotions MvPolynomial
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution {p N : ℕ} (I : Fin p ↪o Fin N) {C : Type} [CommRing C] :
    (Matrix.of fun i k : Fin p => if (i : ℕ) = (I k : ℕ) then (1 : C) else 0).det =
      if ∀ k, (I k : ℕ) = k then 1 else 0 := by
  split_ifs with h
  · have : (Matrix.of fun i k : Fin p => if (i : ℕ) = (I k : ℕ) then (1 : C) else 0) = 1 := by
      ext i k
      simp only [Matrix.of_apply, Matrix.one_apply, h k, Fin.val_inj]
    rw [this, Matrix.det_one]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have hge : ∀ j : Fin p, (j : ℕ) ≤ (I j : ℕ) := fun j => by
      have := StrictMono.id_le (f := fun n : ℕ => if hn : n < p then (I ⟨n, hn⟩ : ℕ) + 0 else n + N) (by
        intro a b hab
        by_cases hb : b < p
        · have ha : a < p := lt_trans hab hb
          simp only [dif_pos ha, dif_pos hb, add_zero]
          exact I.strictMono (show (⟨a, ha⟩ : Fin p) < ⟨b, hb⟩ from hab)
        · simp only [dif_neg hb]
          by_cases ha : a < p
          · simp only [dif_pos ha, add_zero]
            have := (I ⟨a, ha⟩).2
            omega
          · simp only [dif_neg ha]; omega) j
      simpa [j.2] using this
    have hp : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
    let last : Fin p := ⟨p - 1, by omega⟩
    have hlast : p ≤ (I last : ℕ) := by
      have h1 : (k : ℕ) < (I k : ℕ) := lt_of_le_of_ne (hge k) (Ne.symm hk)
      have h2 : ∀ n : ℕ, ∀ hn : (k : ℕ) + n < p, (I k : ℕ) + n ≤ (I ⟨k + n, hn⟩ : ℕ) := by
        intro n
        induction n with
        | zero => intro hn; simp
        | succ n ih =>
          intro hn
          have h3 := ih (by omega)
          have hlt : (I ⟨k + n, by omega⟩ : ℕ) < (I ⟨k + (n + 1), hn⟩ : ℕ) :=
            I.strictMono (show (⟨k + n, by omega⟩ : Fin p) < ⟨k + (n + 1), hn⟩ from by
              rw [Fin.lt_iff_val_lt_val]; simp)
          omega
      have h4 := h2 (p - 1 - k) (by omega)
      have e : (⟨k + (p - 1 - k), by omega⟩ : Fin p) = last := Fin.ext (by simp [last]; omega)
      rw [e] at h4
      omega
    refine Matrix.det_eq_zero_of_column_eq_zero last fun i => ?_
    simp only [Matrix.of_apply]
    rw [if_neg]
    have := i.2
    omega
end Formalism.BasicNotions.Examples₂.NZ
