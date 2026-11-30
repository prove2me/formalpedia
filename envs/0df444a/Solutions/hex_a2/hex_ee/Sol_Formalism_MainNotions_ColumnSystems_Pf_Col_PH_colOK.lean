-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.PH.colOK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:45.269649+00:00
-- url     : https://prove2.me/submissions/97cc9a58-aea2-4419-ae07-9dab692da517

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Theorems.hex_a6.hex_c8.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_H0
import Theorems.hex_da.hex_12.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HS
import Theorems.hex_aa.hex_77.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_nonneg
import Theorems.hex_5a.hex_3e.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_pos_le
import Theorems.hex_58.hex_f4.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_stepV
import Theorems.hex_a0.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_stepC
import Theorems.hex_e2.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_dual1
import Theorems.hex_f3.hex_7d.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_heights
import Theorems.hex_b6.hex_8a.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_heights0
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
private theorem colH_muP_succ_ne_castSucc_iff_vec (h : PH vecc B ka nu) (LL : LiftLetters (Fin (N + 1))) (hv0 : LL.vec 0 = true)
    (hvs : ∀ i : Fin N, LL.vec i.succ = vecc i) (c : ℤ) (i : Fin (N + 1)) :
    (colH (muP nu ka i.castSucc) c < colH (muP nu ka i.succ) c →
      LL.vec i = true ∧ colH (muP nu ka i.succ) c = colH (muP nu ka i.castSucc) c + 1) ∧
    (colH (muP nu ka i.succ) c < colH (muP nu ka i.castSucc) c →
      LL.vec i = false ∧ colH (muP nu ka i.castSucc) c = colH (muP nu ka i.succ) c + 1) := by
  induction i using Fin.cases with
  | zero =>
    obtain ⟨e1, e2⟩ := h.heights0 c
    have := h.nonneg 1
    rw [e1, e2, hv0]
    refine ⟨fun hlt => ⟨rfl, ?_⟩, fun hlt => ?_⟩
    · split_ifs at hlt ⊢ <;> omega
    · exfalso
      split_ifs at hlt <;> omega
  | succ k =>
    obtain ⟨e1, e2⟩ := h.heights k c
    have hm : nu (k.val + 1) ≤ nu (k.val + 2) := h.numono _
    have p1 : 1 ≤ colH (ka k.castSucc) c → c ≤ nu (k.val + 1) := fun hc => h.pos_le k.castSucc hc
    rw [e1, e2, hvs]
    cases hv : vecc k
    · have hc := h.nucov k hv
      have := h.stepC k hv c
      rw [hc]
      refine ⟨fun hlt => ?_, fun hlt => ⟨rfl, ?_⟩⟩
      · exfalso
        split_ifs at hlt <;> omega
      · split_ifs at hlt ⊢ <;> omega
    · obtain ⟨s1, s2, s3⟩ := h.stepV k hv c
      refine ⟨fun hlt => ⟨rfl, ?_⟩, fun hlt => ?_⟩
      · by_cases hx : colH (ka k.castSucc) c < colH (ka k.succ) c
        · have := s3 hx
          split_ifs at hlt ⊢ <;> omega
        · split_ifs at hlt ⊢ <;> omega
      · exfalso
        split_ifs at hlt <;> omega
private theorem one_lt_colH_muP_of_PH_of_lt_one (h : PH vecc B ka nu) {c : ℤ} (hc : ¬ 1 ≤ c) (t : Fin (N + 1 + 1)) :
    1 < colH (muP nu ka t) c := by
  induction t using Fin.cases with
  | zero =>
    rw [H0, h.nu0]
    have := h.hK
    split_ifs <;> omega
  | succ i =>
    rw [HS]
    have h1 := h.nonneg (i.val + 1)
    have h2 := h.dual1 (c := c) (by omega) i
    split_ifs <;> omega
end Formalism.MainNotions.ColumnSystems.Pf.Col
end
end

set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
namespace PH
theorem _root_.solution (h : PH vecc B ka nu) (LL : LiftLetters (Fin (N + 1))) (hv0 : LL.vec 0 = true)
    (hvs : ∀ i : Fin N, LL.vec i.succ = vecc i) (c : ℤ) : ColOK LL (muP nu ka) c := by
  refine ⟨fun j hj hlt => (colH_muP_succ_ne_castSucc_iff_vec h LL hv0 hvs c ⟨j, hj⟩).1 hlt,
    fun j hj hlt => (colH_muP_succ_ne_castSucc_iff_vec h LL hv0 hvs c ⟨j, hj⟩).2 hlt, fun hc => ?_,
    fun hc j hj => one_lt_colH_muP_of_PH_of_lt_one h hc ⟨j, by omega⟩⟩
  have e := H0 nu ka c
  rw [h.nu0] at e
  have e0 : (⟨0, by omega⟩ : Fin (N + 1 + 1)) = 0 := Fin.ext (by simp)
  rw [e0, e]
  split_ifs <;> omega
end PH
end Formalism.MainNotions.ColumnSystems.Pf.Col
