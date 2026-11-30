-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.Ord_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:07:58.126389+00:00
-- url     : https://prove2.me/submissions/e9a85967-85fc-44c7-abfc-5b6ecc1c9f63

import Definitions.hex_ca.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColOKOfPath
import Definitions.hex_cb.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_NmHContrPos
import Theorems.hex_4f.hex_a4.Thm_Formalism_MainNotions_LemmaBAlt_colStep_dvd
import Theorems.hex_48.hex_d2.Thm_Formalism_MainNotions_LemmaBAlt_step_nom
import Theorems.hex_e8.hex_c7.Thm_Formalism_MainNotions_LemmaBAlt_step_van
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ca.hex_06.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_pow
import Theorems.hex_37.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_unused
import Theorems.hex_2d.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_used
import Theorems.hex_c5.hex_98.Thm_Formalism_MainNotions_LemmaBAlt_ZZ_zero
import Theorems.hex_2c.hex_cd.Thm_Formalism_MainNotions_LemmaBAlt_costly_used
import Theorems.hex_4f.hex_b6.Thm_Formalism_MainNotions_LemmaBAlt_oS_pow
import Theorems.hex_ab.hex_e8.Thm_Formalism_MainNotions_LemmaBAlt_oS_succ
import Theorems.hex_1b.hex_ce.Thm_Formalism_MainNotions_LemmaBAlt_oS_zero
import Theorems.hex_52.hex_26.Thm_Formalism_MainNotions_LemmaBAlt_yO_cond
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N r K : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (p : ℕ) (hp0 : p ≠ 0) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (w : O)
    (LL : LiftLetters (Fin N)) (mu : Fin (N + 1) → Fin (r + K) → ℤ) (c : ℤ) (H : ColOK LL mu c)
    (hmono : Monotone LL.pos)
    (hposc : ∀ i j : Fin N, i < j → IsUsed mu c i → IsCostly mu c j → LL.pos i < LL.pos j)
    (ζ : Fin N → Fin (r + K) → MvPolynomial (Fin N × Fin (r + K)) O)
    (ts : TS p (C w) c mu LL.pos ζ (yO w LL)) (j : ℕ) (hj : j ≤ N) :
    ∀ s : ℤ, (∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s) → ∀ J,
      C w ^ oS p LL.pos mu c j s ∣ ts.T s (ZZ p ζ LL.pos mu c j s) J ∧
      (¬ NmH c (colH (mu ⟨j, by omega⟩) c) J →
        C w ^ (oS p LL.pos mu c j s + 1) ∣ ts.T s (ZZ p ζ LL.pos mu c j s) J) := by
  induction j with
  | zero =>
    intro s _ J
    rw [ZZ_zero, oS_zero]
    refine ⟨by simp, fun hn => ?_⟩
    have hJ : J ≠ ∅ := by
      rintro rfl
      apply hn
      refine ⟨fun hc => ⟨by rw [H.start hc]; simp, fun hr a ha => ?_, by simp⟩, by simp⟩
      rw [H.start hc] at hr; omega
    rw [ts.base s J hJ]; exact dvd_zero _
  | succ j ih =>
    intro s hs J
    have h : j < N := hj
    have ih' := ih (by omega)
    by_cases hu : colH (mu ⟨j, by omega⟩) c = colH (mu ⟨j + 1, by omega⟩) c
    · have hnc : ¬ IsCostly mu c ⟨j, h⟩ := fun hc => costly_used mu c _ hc hu
      rw [ZZ_unused p _ _ mu c s j h hu, oS_succ p _ mu c s j h, if_neg hnc, add_zero, ← hu]
      exact ih' s (fun i hi => hs i (by omega)) J
    · set s0 := LL.pos ⟨j, h⟩ with hs0
      have hs0s : s0 ≤ s := hs ⟨j, h⟩ (by simp) hu
      have hprev : ∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s0 := fun i hi _ =>
        hmono (show i ≤ ⟨j, h⟩ from Fin.le_def.mpr (by simp; omega))
      have hWy : ∀ m : Fin (r + K), condUS LL ⟨j, h⟩ m → C w ∣ yO w LL ⟨j, h⟩ m := fun m hm => by
        rw [yO_cond _ _ _ _ hm]; exact Dvd.intro _ rfl
      have stepA : ∀ J, C w ^ oS p LL.pos mu c (j + 1) s0 ∣
            ts.T s0 (colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (ζ ⟨j, h⟩)
              (ZZ p ζ LL.pos mu c j s0)) J ∧
          (¬ NmH c (colH (mu ⟨j + 1, by omega⟩) c) J → C w ^ (oS p LL.pos mu c (j + 1) s0 + 1) ∣
            ts.T s0 (colStep c (colH (mu ⟨j, by omega⟩) c) (colH (mu ⟨j + 1, by omega⟩) c) (ζ ⟨j, h⟩)
              (ZZ p ζ LL.pos mu c j s0)) J) := by
        intro J
        rw [hs0, ts.step j h, ← hs0, oS_succ p _ mu c s0 j h]
        by_cases hc : IsCostly mu c ⟨j, h⟩
        · have hs1 : ∀ i : Fin N, i.val < j → IsUsed mu c i → LL.pos i ≤ s0 - 1 := fun i hi hui => by
            have := hposc i ⟨j, h⟩ (Fin.lt_def.mpr (by simpa using hi)) hui hc
            omega
          have e1 : (s0 - (s0 - 1)).toNat = 1 := by omega
          have hpw := ts.pw (s0 - 1) s0 (ZZ p ζ LL.pos mu c j (s0 - 1)) (oS p LL.pos mu c j (s0 - 1)) (by omega)
            (fun J => (ih' (s0 - 1) hs1 J).1)
          rw [← ZZ_pow p hp0 _ _ mu c j (by omega) (s0 - 1) s0 (by omega) hs1,
            ← oS_pow p _ mu c j (s0 - 1) s0 (by omega) hs1] at hpw
          have d0 : ∀ J', C w ^ oS p LL.pos mu c j s0 ∣ ts.T s0 (ZZ p ζ LL.pos mu c j s0) J' :=
            fun J' => (hpw J').1
          have d2 : ∀ J', ¬ NmH c (colH (mu ⟨j, by omega⟩) c) J' →
              C w ^ (oS p LL.pos mu c j s0 + 2) ∣ ts.T s0 (ZZ p ζ LL.pos mu c j s0) J' :=
            fun J' hn => ((hpw J').2 ((ih' (s0 - 1) hs1 J').2 hn)).2 (by omega)
          rw [if_pos hc, ← hs0]
          simp only [sub_self, Int.toNat_zero, pow_zero]
          have tcond : ∀ m J', condUS LL ⟨j, h⟩ m → C w ^ (oS p LL.pos mu c j s0 + 1) ∣
              yO w LL ⟨j, h⟩ m * ts.T s0 (ZZ p ζ LL.pos mu c j s0) J' := fun m J' hm => by
            rw [pow_succ, mul_comm (C w ^ _)]; exact mul_dvd_mul (hWy m hm) (d0 J')
          refine ⟨colStep_dvd _ c _ _ hu _ _ J fun m => ?_, fun hn => colStep_dvd _ c _ _ hu _ _ J fun m => ?_⟩
          · by_cases hm : condUS LL ⟨j, h⟩ m
            · exact ⟨fun _ _ => tcond m _ hm, fun _ _ => tcond m _ hm⟩
            · have hv := step_van LL mu c H j h hc m hm J
              exact ⟨fun hw hmJ => Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans (d2 _ (hv.1 hw hmJ))) _,
                fun hw hmJ => Dvd.dvd.mul_left ((pow_dvd_pow _ (by omega)).trans (d2 _ (hv.2 hw hmJ))) _⟩
          · by_cases hm : condUS LL ⟨j, h⟩ m
            · have hv := step_nom LL mu c H j h m (iff_of_true hm hc) J
              exact ⟨fun hw hmJ => Dvd.dvd.mul_left (d2 _ (fun hh => hn (hv.1 hw hmJ hh))) _,
                fun hw hmJ => Dvd.dvd.mul_left (d2 _ (fun hh => hn (hv.2 hw hmJ hh))) _⟩
            · have hv := step_van LL mu c H j h hc m hm J
              exact ⟨fun hw hmJ => Dvd.dvd.mul_left (d2 _ (hv.1 hw hmJ)) _,
                fun hw hmJ => Dvd.dvd.mul_left (d2 _ (hv.2 hw hmJ)) _⟩
        · have d0 := fun J' => (ih' s0 hprev J').1
          have d1 := fun J' => (ih' s0 hprev J').2
          rw [if_neg hc, add_zero]
          refine ⟨colStep_dvd _ c _ _ hu _ _ J fun m =>
            ⟨fun _ _ => Dvd.dvd.mul_left (d0 _) _, fun _ _ => Dvd.dvd.mul_left (d0 _) _⟩,
            fun hn => colStep_dvd _ c _ _ hu _ _ J fun m => ?_⟩
          by_cases hm : condUS LL ⟨j, h⟩ m
          · have tcond : ∀ J', C w ^ (oS p LL.pos mu c j s0 + 1) ∣
                yO w LL ⟨j, h⟩ m * ts.T s0 (ZZ p ζ LL.pos mu c j s0) J' := fun J' => by
              rw [pow_succ, mul_comm (C w ^ _)]; exact mul_dvd_mul (hWy m hm) (d0 J')
            exact ⟨fun _ _ => tcond _, fun _ _ => tcond _⟩
          · have hv := step_nom LL mu c H j h m (iff_of_false hm hc) J
            exact ⟨fun hw hmJ => Dvd.dvd.mul_left (d1 _ (fun hh => hn (hv.1 hw hmJ hh))) _,
              fun hw hmJ => Dvd.dvd.mul_left (d1 _ (fun hh => hn (hv.2 hw hmJ hh))) _⟩
      have hpw := ts.pw s0 s _ (oS p LL.pos mu c (j + 1) s0) hs0s (fun J => (stepA J).1) J
      have hle : ∀ i : Fin N, i.val < j + 1 → IsUsed mu c i → LL.pos i ≤ s0 := fun i hi _ =>
        hmono (show i ≤ ⟨j, h⟩ from Fin.le_def.mpr (by simp; omega))
      rw [ZZ_used p _ _ mu c s j h hu, ← hs0, oS_pow p _ mu c (j + 1) s0 s hs0s hle]
      exact ⟨hpw.1, fun hn => (hpw.2 ((stepA J).2 hn)).1⟩
end Formalism.MainNotions.LemmaBAlt
