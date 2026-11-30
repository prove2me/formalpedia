-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.commute_Avr_Bvr_of_commute_siteOps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:26:29.350704+00:00
-- url     : https://prove2.me/submissions/368bf0c7-0e79-4cf6-915f-f395521f2a3a

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ}
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution {L : LevelData A r} {x : A} (hx : ∀ y ∈ siteOps L, Commute x y) (Y : ℂ) :
    Commute x (L.Avr Y) ∧ Commute x (L.Bvr Y) := by
  have key : ∀ ms : List (Matrix (Fin 2) (Fin 2) A), (∀ M ∈ ms, ∀ i j, Commute x (M i j)) →
      ∀ i j, Commute x (ms.prod i j) := by
    intro ms
    induction ms with
    | nil =>
      intro _ i j
      rw [List.prod_nil, Matrix.one_apply]
      split_ifs
      · exact Commute.one_right x
      · exact Commute.zero_right x
    | cons M ms ih =>
      intro hms i j
      rw [List.prod_cons, Matrix.mul_apply]
      exact Commute.sum_right _ _ _ (fun k _ =>
        (hms M (by simp) i k).mul_right (ih (fun N hN => hms N (by simp [hN])) k j))
  have hpb : ∀ l, Commute x (L.pb l) := fun l => hx _ (by simp [siteOps])
  have hcb : ∀ l, Commute x (L.cb l) := fun l => hx _ (by simp [siteOps])
  have hcbi : ∀ l, Commute x (L.cbi l) := fun l => hx _ (by simp [siteOps])
  have hT : ∀ M ∈ (List.ofFn (L.Tvl Y)).reverse, ∀ i j, Commute x (M i j) := by
    intro M hM
    rw [List.mem_reverse, List.mem_ofFn] at hM
    obtain ⟨l, rfl⟩ := hM
    intro i j
    fin_cases i <;> fin_cases j <;> simp [R.LevelData.Tvl] <;>
      first
      | exact (Algebra.commute_algebraMap_right Y x).sub_right (hpb l)
      | exact (hcb l).neg_right
      | exact hcb l
      | exact hcbi l
      | exact Commute.zero_right x
  refine ⟨?_, ?_⟩
  · unfold R.LevelData.Avr R.LevelData.Tvprod
    exact key _ hT 0 0
  · unfold R.LevelData.Bvr R.LevelData.Tvprod
    exact key _ hT 1 0
end Formalism.FourierDecayAlt.TL
