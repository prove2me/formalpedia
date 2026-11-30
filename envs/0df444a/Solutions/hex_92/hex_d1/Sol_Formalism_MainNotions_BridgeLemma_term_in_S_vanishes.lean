-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.term_in_S_vanishes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:00:38.125614+00:00
-- url     : https://prove2.me/submissions/4b03f9e2-1fc4-4884-afc2-8afbe9ec9494

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
import Theorems.hex_cb.hex_96.Thm_P2M_Formalism_MainNotions_BridgeLemma_tie_Dl_eq__d13a5a252e5e
import Theorems.hex_7c.hex_7c.Thm_Formalism_MainNotions_BridgeLemma_tie_Xa_le_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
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


section
noncomputable section
namespace Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Rec
variable {D : D7} (X : TermTie D)
end Rec
section Packets
variable {D : D7} (X : TermTie D)
private theorem Zhat_castSucc_eq_zero {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
    {T T' : E} (F : FlagG S r T) (F' : FlagG S r T') (he : ∀ a, F'.e a - F.e a ∈ F.Xa a.val)
    (hz : F'.z - F.z ∈ F.X) (a : Fin r) (b : Fin (r + 1)) : Zhat F F' (Fin.castSucc a) b = 0 := by

  have hker : ∀ v ∈ F.X, S.hT (F.e a) v = 0 := by
    intro v hv
    unfold Formalism.MainNotions.S.FlagG.X at hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      exact F.e_iso a c
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  induction b using Fin.lastCases with
  | last =>
    simp only [Formalism.MainNotions.S.Zhat, Formalism.MainNotions.S.brS, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_castSucc, Fin.snoc_last]
    rw [show F'.z = F.z + (F'.z - F.z) by abel, map_add, F.z_orth a, hker _ hz, add_zero]
  | cast b =>
    simp only [Formalism.MainNotions.S.Zhat, Formalism.MainNotions.S.brS, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_castSucc]
    rw [show F'.e b = F.e b + (F'.e b - F.e b) by abel, map_add, F.e_iso a b,
      hker _ (tie_Xa_le_X F _ (he b)), add_zero]
private theorem Gflag_eq_zero_of_sub_mem {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
    {T : E} (F F' : FlagG S r T) (he : ∀ a, F'.e a - F.e a ∈ F.Xa a.val) (hz : F'.z - F.z ∈ F.X)
    (hT : star T = T) : Gflag F F' = 0 := by
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have hzz : F'.z = F.z := by
      have h0 : F.X = ⊥ := by
        unfold Formalism.MainNotions.S.FlagG.X
        rw [Set.range_eq_empty, Submodule.span_empty]
      rw [h0, Submodule.mem_bot, sub_eq_zero] at hz
      exact hz
    have kF : ∀ i : Fin (0 + 1), F.fvec i = F.z := by
      intro i
      induction i using Fin.lastCases with
      | last => simp only [Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_last]
      | cast i => exact i.elim0
    have kF' : ∀ i : Fin (0 + 1), F'.fvec i = F'.z := by
      intro i
      induction i using Fin.lastCases with
      | last => simp only [Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_last]
      | cast i => exact i.elim0
    have h1 : Dl F F' 1 = -T := by
      rw [tie_Dl_eq' F F' 1 le_rfl, Matrix.det_unique]
      simp only [Matrix.submatrix_apply, Formalism.MainNotions.S.Zhat, Formalism.MainNotions.S.brS, kF, kF']
      rw [hzz, F.z_norm]
    have h2 : Dl F F' 0 = 1 := by
      rw [tie_Dl_eq' F F' 0 (Nat.zero_le _), Matrix.det_isEmpty]
    simp only [Formalism.MainNotions.S.Gflag, zero_add, h1, h2, star_neg, hT, star_one]
    ring
  · have hrow : ∀ (l : ℕ) (hl : l ≤ r + 1) (h0 : 0 < l), Dl F F' l = 0 := by
      intro l hl h0
      rw [tie_Dl_eq' F F' l hl]
      refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, h0⟩ (fun j => ?_)
      rw [Matrix.submatrix_apply]
      have hc : (Fin.castLE hl ⟨0, h0⟩ : Fin (r + 1)) = Fin.castSucc ⟨0, hr⟩ := Fin.ext rfl
      rw [hc]
      exact Zhat_castSucc_eq_zero F F' he hz ⟨0, hr⟩ _
    unfold Formalism.MainNotions.S.Gflag
    rw [hrow (r + 1) le_rfl (Nat.succ_pos r), hrow r (Nat.le_succ r) hr]
    simp
end Packets
section Fam
variable {eps : ℝ} (Fm : FamP eps)
end Fam
end Formalism.MainNotions.BridgeLemma
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : TermTie D) {u : D.what₂.Word} (t : D.s.Term u u) (h : D.s.inS t) : D.s.Gterm t = 0 := by
  obtain ⟨he, hz⟩ := (X.inS_iff t).1 h
  have hG : Gval (X.fl t) (X.fl' t) = 0 :=
    Gflag_eq_zero_of_sub_mem (X.fl t).fl (X.fl' t).fl he hz (by simp)
  have h2 := X.G_eq t
  rw [hG] at h2
  exact (map_eq_zero_iff _ (algebraMap _ _).injective).1 h2
end Formalism.MainNotions.BridgeLemma
