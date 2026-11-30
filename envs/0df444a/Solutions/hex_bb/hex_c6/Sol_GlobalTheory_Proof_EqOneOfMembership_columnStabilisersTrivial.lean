-- Prove2me | solution 1 for GlobalTheory.Proof.EqOneOfMembership.columnStabilisersTrivial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:35.675932+00:00
-- url     : https://prove2.me/submissions/57a6fbbb-9e8c-4475-a350-1a1815606a47

import Mathlib
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_ce.hex_3f.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_TrivialColumnStabiliser
import Definitions.hex_21.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqOneOfMembership
import Theorems.hex_a4.hex_37.Thm_GlobalTheory_Proof_EqOneOfMembership_eq_one_of_mem
import Theorems.hex_26.hex_76.Thm_Formalism_MainNotions_StandardLattice_finrank_host
import Theorems.hex_f0.hex_a3.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TrivialColumnStabiliser_mem_stabGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.EqOneOfMembership
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice GlobalTheory.IndefiniteRowSideFullHecke.TrivialColumnStabiliser
open scoped TensorProduct
namespace GlobalTheory.Proof.EqOneOfMembership
theorem _root_.solution : ColumnStabilisersTrivial := by
  intro D Lv u hbig hs y hy
  let _ := D.host.cmStar
  obtain ⟨i, hi⟩ := hbig
  have hf : D.R.f ≠ 0 := by unfold Ranks.f Ranks.n; positivity
  obtain ⟨v, hv⟩ := (Nat.card_ne_zero.1 ((hs i).1.trans_ne hf)).1
  rw [eq_bot_iff]
  intro γ hγ
  rw [mem_stabGroup] at hγ
  exact Subgroup.mem_bot.2 (eq_one_of_mem (Lv u) i (D.host.g_prime i)
    (by rw [finrank_host D]; exact hi) hv hy hγ.1 hγ.2)
end GlobalTheory.Proof.EqOneOfMembership
