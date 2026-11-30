-- Prove2me | solution 1 for PositivityTheory.RgHe.Dec.down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:29:07.893152+00:00
-- url     : https://prove2.me/submissions/a465d9ba-a335-44e1-99f3-1318234d0a99

import Definitions.hex_62.hex_9d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_FlipDecAlt
import Definitions.hex_88.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_FlipDecomposition_OccurrenceOfWalk
import Theorems.hex_9f.hex_cc.Thm_PositivityTheory_RgHe_Dec_gp_shift
import Theorems.hex_ba.hex_53.Thm_PositivityTheory_RgHe_Dec_mono_down
import Theorems.hex_95.hex_9d.Thm_PositivityTheory_RgHe_Dec_cond_down_l
import Theorems.hex_31.hex_aa.Thm_PositivityTheory_RgHe_Dec_cond_down_m
import Theorems.hex_62.hex_1f.Thm_PositivityTheory_RgHe_Dec_shL_down
import Theorems.hex_d3.hex_4c.Thm_PositivityTheory_RgHe_Dec_shM_down_l
import Theorems.hex_ec.hex_9b.Thm_PositivityTheory_RgHe_Dec_shM_down
import Theorems.hex_0b.hex_36.Thm_PositivityTheory_RgHe_Dec_shL_down_m
import Theorems.hex_1a.hex_8e.Thm_PositivityTheory_RgHe_Dec_sum_down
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
open Finset
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.Dec
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition
variable {n : ℕ}
namespace PositivityTheory.RgHe.Dec
theorem _root_.solution (hL : StepL) (hM : StepM) {ε : Fin (n + 1) → Bool} {lam : Fin (n + 1) → ℝ} {ε' : Fin n → Bool}
    {mu : Fin n → ℝ} {e : Fin n ⊕ Unit ≃ Fin (n + 1)} (hG : Gp ε lam ε' mu e) :
    ∀ (k : ℕ) (b : Fin (n + 1) ⊕ Fin n → ℕ), ∑ y, b y = k → Mono lam mu b →
      OccAt ε (shL lam b) ε' (shM mu b) e → OccAt ε lam ε' mu e := by
  intro k
  induction k with
  | zero =>
    intro b hs _ ho
    have h0 : ∀ y, b y = 0 := fun y => (Finset.sum_eq_zero_iff.1 hs) y (mem_univ y)
    have e1 : shL lam b = lam := by funext i; simp [shL, h0]
    have e2 : shM mu b = mu := by funext i; simp [shM, h0]
    rwa [e1, e2] at ho
  | succ k ih =>
    intro b hs hb ho
    have hne : (univ.filter fun y => 0 < b y).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      have : ∑ y, b y = 0 := Finset.sum_eq_zero fun y _ => by have := h (mem_univ y); omega
      omega
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (Sum.elim lam mu) hne
    have hx' : 0 < b x := (mem_filter.1 hx).2
    have hmin' : ∀ y, 0 < b y → Sum.elim lam mu x ≤ Sum.elim lam mu y := fun y hy => hmin y (mem_filter.2 ⟨mem_univ y, hy⟩)
    have hb' := mono_down hG.hc hG.hc' hb hx' hmin'
    have hs' : ∑ y, Function.update b x (b x - 1) y = k := by have := sum_down b x hx'; omega
    refine ih _ hs' hb' ?_
    have hGb := gp_shift hG hb
    have hGb' := gp_shift hG hb'
    rcases x with s | j
    · rw [shL_down lam b s hx', shM_down_l] at hGb' ⊢
      exact hL n ε _ ε' _ e hGb s hGb' (cond_down_l hG.hc hG.hc' hb hx' hmin' s rfl) ho
    · rw [shM_down mu b j hx', shL_down_m] at hGb' ⊢
      exact hM n ε _ ε' _ e hGb j hGb' (cond_down_m hG.hc hG.hc' hb hx' hmin' j rfl) ho
end PositivityTheory.RgHe.Dec
