-- Prove2me | solution 1 for WiesemannRMDP.SRect.fixed_point_assembled
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-12T15:35:20.774181+00:00
-- url     : https://prove2.me/submissions/45165aac-71f3-4a43-b1de-e7960c71fc5a

import Mathlib
import Definitions.hex_33.hex_de.Def_FoundationsML_ReinforcementLearning_IsTransitionKernel
import Definitions.hex_17.hex_46.Def_FoundationsML_ReinforcementLearning_IsPolicy
import Definitions.hex_81.hex_15.Def_FoundationsML_ReinforcementLearning_InducedTransition
import Definitions.hex_4e.hex_9b.Def_FoundationsML_ReinforcementLearning_InducedReward
import Definitions.hex_fd.hex_8b.Def_WiesemannRMDP_SRect_Model

open WiesemannRMDP.SRect FoundationsML.ReinforcementLearning Matrix

theorem solution {St Act : Type*} [Fintype St] [Fintype Act]
    [Nonempty St] [Nonempty Act] {q L : ℕ} (M : Model St Act q L) (hM : M.Standing)
    (wstar : St → ℝ) (hfix : M.phiImprove wstar = wstar)
    (πs : St → St → Act → ℝ) (hπs : ∀ s, IsPolicy (πs s))
    (hmax : ∀ s, ∀ π : St → Act → ℝ, IsPolicy π → M.phiEval π wstar s ≤ M.phiEval (πs s) wstar s) :
    IsPolicy (fun s a => πs s s a) ∧ M.phiEval (fun s a => πs s s a) wstar = wstar := by
  constructor
  · intro s
    exact hπs s s
  · funext s
    have hrow : M.phiEval (fun s a => πs s s a) wstar s = M.phiEval (πs s) wstar s := by
      simp only [Model.phiEval, Model.rhat, Model.Phat,
        FoundationsML.ReinforcementLearning.InducedReward,
        FoundationsML.ReinforcementLearning.InducedTransition, Matrix.of_apply]
    rw [hrow]
    have hsup : M.phiEval (πs s) wstar s
        = ⨆ π : {π : St → Act → ℝ // IsPolicy π}, M.phiEval π.1 wstar s := by
      apply le_antisymm
      · have hbdd : BddAbove (Set.range (fun π : {π : St → Act → ℝ // IsPolicy π} =>
            M.phiEval π.1 wstar s)) :=
          ⟨M.phiEval (πs s) wstar s, by
            rintro y ⟨π, rfl⟩
            exact hmax s π.1 π.2⟩
        exact le_ciSup hbdd ⟨πs s, hπs s⟩
      · haveI : Nonempty {π : St → Act → ℝ // IsPolicy π} := ⟨⟨πs s, hπs s⟩⟩
        exact ciSup_le (fun π => hmax s π.1 π.2)
    have hw : (⨆ π : {π : St → Act → ℝ // IsPolicy π}, M.phiEval π.1 wstar s) = wstar s := by
      rw [← show M.phiImprove wstar s
          = ⨆ π : {π : St → Act → ℝ // IsPolicy π}, M.phiEval π.1 wstar s from rfl]
      exact congrFun hfix s
    rw [hsup, hw]
