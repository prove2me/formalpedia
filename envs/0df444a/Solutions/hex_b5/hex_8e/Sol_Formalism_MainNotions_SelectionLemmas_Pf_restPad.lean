-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.restPad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:27:49.237892+00:00
-- url     : https://prove2.me/submissions/ce524e78-c115-4948-88f1-f9b99f3032dd

import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Definitions.hex_f7.hex_36.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DivMulSubLeDivSubDiv
import Theorems.hex_5c.hex_86.Thm_Formalism_MainNotions_SelectionLemmas_Pf_div_mul_sub_le_div_sub_div
import Theorems.hex_20.hex_4e.Thm_Formalism_MainNotions_SelectionLemmas_Pf_eZ_lt_mul_Qc
import Theorems.hex_40.hex_96.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_la_lt
import Theorems.hex_fc.hex_3c.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_comb_frame_top
import Theorems.hex_36.hex_fd.Thm_Formalism_MainNotions_SelectionLemmas_Pf_Pz_pos
import Theorems.hex_b7.hex_60.Thm_Formalism_MainNotions_SelectionLemmas_Pf_family_degrees_admissible
import Theorems.hex_75.hex_ee.Thm_Formalism_MainNotions_SelectionLemmas_Pf_fr_lt_fr_of_lt_of_valid
import Theorems.hex_45.hex_c1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_letters_bounds
import Theorems.hex_ef.hex_3d.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_LLsub
import Theorems.hex_a4.hex_f8.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_PzQc
import Theorems.hex_16.hex_19.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_frlate
import Theorems.hex_d8.hex_ec.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_late_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution : RestPad 1088 := by
  classical
  intro p n' r K _ _ _ X hX hLa hk la hla e he j
  have hV := hX.valid
  have hp := hX.prime.pos
  have hr : 0 < r := NeZero.pos r
  constructor
  · intro x hx hW
    have hb := mem_letters_bounds hx
    obtain ⟨i, hi, rfl⟩ := comb_frame_top X.F hV (j - 1) x hb.2.2 hb.1 (r - 1) (Nat.sub_lt hr Nat.one_pos) hW
    have hval : X.bfam p K la e j (X.F.fr (j - 1) i) =
        (X.nz p K la (j - 1) (X.F.fr (j - 1) i) - X.eZ e (j - 1) ⟨i, hi⟩) / X.Qc p K (j - 1) := by
      unfold Dat.bfam
      rw [if_pos hx, if_pos hW, Finset.sum_eq_single (⟨i, hi⟩ : Fin r)]
      · rw [if_pos rfl]
      · intro b _ hb'
        rw [if_neg]
        intro heq
        apply hb'
        apply Fin.ext
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact absurd heq.symm (ne_of_lt (fr_lt_fr_of_lt_of_valid hV (j - 1) b.val i h hi))
        · exact absurd heq (ne_of_lt (fr_lt_fr_of_lt_of_valid hV (j - 1) i b.val h b.isLt))
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hval]
    have hPQ := sum_PzQc hX (j - 1) _ hW
    rw [sub_add_cancel] at hPQ
    unfold Dat.Bw
    rw [← hPQ]
    unfold Dat.nz
    exact div_mul_sub_le_div_sub_div _ _ _ _ _ (r + K) r (Pz_pos hp _ _) (by unfold Dat.Qc; exact pow_pos hp _)
      (sum_la_lt hX la hla (j - 1) _ (sum_frlate X hV (j - 1) ⟨i, hi⟩)) (eZ_lt_mul_Qc hX la e he (j - 1) ⟨i, hi⟩)
  · intro x hx
    have hl := sum_LLsub X hV j x hx
    obtain ⟨h1, h2, -, -⟩ := sum_late_mem hl.1
    have hval : X.bfam p K la e j x = X.nz p K la j x := by
      unfold Dat.bfam
      rw [if_pos h1, if_neg h2, if_neg (not_le.mpr hl.2)]
    rw [hval]
    exact family_degrees_admissible hr hp (fun j x hx => (sum_LLsub X hV j x hx).1) la hla j x hx
end Formalism.MainNotions.SelectionLemmas.Pf
