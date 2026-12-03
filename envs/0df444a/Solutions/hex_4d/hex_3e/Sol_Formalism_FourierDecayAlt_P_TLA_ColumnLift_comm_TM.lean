-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.ColumnLift.comm_TM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:02:09.959242+00:00
-- url     : https://prove2.me/submissions/ff3abbd1-a7b3-422e-8a2b-0e3171e9ec8f

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.ColumnLift
theorem _root_.solution {L : LevelData A r} {x : A} (hx : ∀ y ∈ siteOps L, Commute x y) (Y : ℂ) :
    Commute x (L.Avr Y) ∧ Commute x (L.Bvr Y) := by
  have hp : ∀ l, Commute x (L.pb l) := fun l => hx _ (by simp [siteOps])
  have hc : ∀ l, Commute x (L.cb l) := fun l => hx _ (by simp [siteOps])
  have hci : ∀ l, Commute x (L.cbi l) := fun l => hx _ (by simp [siteOps])
  have key : ∀ (l : List (Matrix (Fin 2) (Fin 2) A)), (∀ M ∈ l, ∀ i j, Commute x (M i j)) →
      ∀ i j, Commute x (l.prod i j) := by
    intro l
    induction l with
    | nil =>
      intro _ i j
      rw [List.prod_nil, Matrix.one_apply]
      split_ifs
      · exact Commute.one_right x
      · exact Commute.zero_right x
    | cons M l ih =>
      intro h i j
      rw [List.prod_cons, Matrix.mul_apply]
      refine Commute.sum_right _ _ _ (fun k _ => ?_)
      exact (h M (List.mem_cons_self ..) i k).mul_right (ih (fun N hN => h N (List.mem_cons_of_mem _ hN)) k j)
  have hT : ∀ M ∈ (List.ofFn (L.Tvl Y)).reverse, ∀ i j, Commute x (M i j) := by
    intro M hM i j
    rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨l, rfl⟩ := hM
    fin_cases i <;> fin_cases j <;> simp [Formalism.FourierDecayAlt.R.LevelData.Tvl, hc, hci] <;>
      first
      | exact Commute.sub_right (Algebra.commutes Y x).symm (hp l)
      | exact hc l
      | exact (hc l).neg_right
      | exact hci l
  exact ⟨key _ hT 0 0, key _ hT 1 0⟩
end Formalism.FourierDecayAlt.P.TLA.ColumnLift
