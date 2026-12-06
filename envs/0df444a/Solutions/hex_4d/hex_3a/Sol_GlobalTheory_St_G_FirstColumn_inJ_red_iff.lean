-- Prove2me | solution 1 for GlobalTheory.St.G.FirstColumn.inJ_red_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T20:43:38.531478+00:00
-- url     : https://prove2.me/submissions/7ef6d383-58cb-4e24-b3be-a90ee04a5547

import Mathlib
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_16.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIff
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstColumn
namespace GlobalTheory.St.G.FirstColumn
theorem _root_.solution (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (g : ℕ)
    (hg : IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) =
      Ideal.span {((g : ℕ) : v.adicCompletionIntegers F)})
    {n : ℕ} (t : ℕ) (X : Matrix (Fin n) (Fin n) (v.adicCompletion F))
    (hX : ∀ a b, X a b ∈ v.adicCompletionIntegers F) :
    InJ n t n false (redM F v X) ↔ ∀ a b : Fin n, b ≤ a → ∃ w ∈ (v.adicCompletionIntegers F).toSubring,
      X a b - (if a = b then 1 else 0) = (g : v.adicCompletion F) * w := by
  have hiff : ∀ a b, (∃ w ∈ (v.adicCompletionIntegers F).toSubring,
      X a b - (if a = b then 1 else 0) = (g : v.adicCompletion F) * w) ↔
      redM F v X a b = if a = b then 1 else 0 := by
    intro a b
    have hred : redM F v X a b = IsLocalRing.residue _ ⟨X a b, hX a b⟩ := dif_pos (hX a b)
    obtain ⟨d, hd1, hd2⟩ : ∃ d : v.adicCompletionIntegers F,
        IsLocalRing.residue (v.adicCompletionIntegers F) d = (if a = b then 1 else 0) ∧
        (d : v.adicCompletion F) = if a = b then 1 else 0 := by
      by_cases h : a = b
      · exact ⟨1, by simp [h], by simp [h]⟩
      · exact ⟨0, by simp [h], by simp [h]⟩
    rw [hred, ← hd1, ← hd2, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hg,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨w, hw, e⟩
      refine ⟨⟨w, hw⟩, ?_⟩
      apply Subtype.ext
      show w * (g : v.adicCompletion F) = X a b - d
      rw [e, mul_comm]
    · rintro ⟨w, e⟩
      refine ⟨w, w.2, ?_⟩
      have h := congrArg Subtype.val e
      have h' : (w : v.adicCompletion F) * (g : v.adicCompletion F) = X a b - d := h
      rw [← h', mul_comm]
  have hblk : ∀ x : Fin n, blkOf n t x = x := fun x => if_pos x.2
  constructor
  · rintro ⟨h1, h2, -, -⟩ a b hba
    rw [hiff]
    rcases eq_or_lt_of_le hba with e | e
    · subst e
      rw [if_pos rfl]
      exact h2 b b.2
    · rw [if_neg e.ne']
      exact h1 a b (by rw [hblk, hblk]; exact e)
  · intro h
    refine ⟨fun x y hxy => ?_, fun x _ => ?_, fun x y hy => absurd y.2 (by omega), fun h' => by cases h'⟩
    · have hlt : y < x := by
        rw [hblk, hblk] at hxy
        exact hxy
      have h3 := (hiff x y).1 (h x y hlt.le)
      rwa [if_neg hlt.ne'] at h3
    · have h3 := (hiff x x).1 (h x x le_rfl)
      rwa [if_pos rfl] at h3
end GlobalTheory.St.G.FirstColumn
