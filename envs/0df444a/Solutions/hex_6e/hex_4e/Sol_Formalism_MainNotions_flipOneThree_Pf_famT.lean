-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.famT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:09.852049+00:00
-- url     : https://prove2.me/submissions/131bc97e-e21e-4341-932d-827082fc57e7

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth
import Theorems.hex_3f.hex_b8.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_res_p
import Theorems.hex_86.hex_de.Thm_Formalism_MainNotions_flipOneThree_Pf_det_updateRow_one
import Theorems.hex_8b.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_phi_col
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f8.hex_b3.Thm_Formalism_MainNotions_flipOneThree_Pf_edgeT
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (c : Fin k → R.W ⧸ Ideal.span {(p : R.W)}) (j : Fin k) (a : Fin k → R.W)
    (ha : ∀ i, R.res (a i) * c j = c i) :
    IsEdge p n' 1 (⟨colSpan R.W (mapM (VT R j a) * dj j (p : R.Qq)),
        colSpan R.W (1 : Matrix (Fin k) (Fin k) R.Qq)⟩ : Edge R.W R.Qq k) ∧
      (∀ x ∈ colSpan R.W (mapM (VT R j a) * dj j (p : R.Qq)), ∃ w : Fin k → R.W, x = emb w ∧ phi R c w = 0) ∧
      ∀ i, i ≠ j → (emb (fun l => VT R j a l i) : Fin k → R.Qq) ∈
        colSpan R.W (mapM (VT R j a) * dj j (p : R.Qq)) := by
  have hdet : IsUnit (VT R j a).det := by
    unfold VT
    rw [det_updateRow_one]
    simp
  refine ⟨edgeT R (VT R j a) hdet j, ?_, ?_⟩
  · intro x hx
    unfold colSpan at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c0, rfl⟩ := hx
      refine ⟨fun i => VT R j a i c0 * (if c0 = j then (p : R.W) else 1), ?_, ?_⟩
      · funext i
        by_cases hc : c0 = j <;> simp [emb, mapM, dj, Matrix.mul_diagonal, hc]
      · by_cases hc : c0 = j
        · subst hc
          unfold phi
          apply Finset.sum_eq_zero
          intro l _
          simp [map_mul, R.res_p]
        · simp only [hc, if_false, mul_one]
          rw [phi_col R c j a c0 hc, ha c0, sub_self]
    | zero =>
      refine ⟨0, ?_, ?_⟩
      · funext i
        simp [emb]
      · unfold phi
        simp
    | add x y _ _ hx hy =>
      obtain ⟨w1, rfl, h1⟩ := hx
      obtain ⟨w2, rfl, h2⟩ := hy
      refine ⟨w1 + w2, ?_, ?_⟩
      · funext i
        simp [emb]
      · unfold phi at h1 h2 ⊢
        simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
    | smul r x _ hx =>
      obtain ⟨w, rfl, hw⟩ := hx
      refine ⟨r • w, ?_, ?_⟩
      · funext i
        simp [emb, Algebra.smul_def]
      · unfold phi at hw ⊢
        simp only [Pi.smul_apply, smul_eq_mul, map_mul]
        calc ∑ l, c l * (R.res r * R.res (w l)) = R.res r * ∑ l, c l * R.res (w l) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro l _
              ring
          _ = 0 := by rw [hw, mul_zero]
  · intro i hij
    apply Submodule.subset_span
    refine ⟨i, ?_⟩
    funext l
    simp [emb, mapM, dj, Matrix.mul_diagonal, hij]
end Formalism.MainNotions.flipOneThree.Pf
