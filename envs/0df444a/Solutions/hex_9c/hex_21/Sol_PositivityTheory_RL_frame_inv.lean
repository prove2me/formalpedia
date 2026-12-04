-- Prove2me | solution 1 for PositivityTheory.RL.frame_inv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:24:02.619397+00:00
-- url     : https://prove2.me/submissions/13cc6d2d-49e8-4cb9-ac42-37058848ae57

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_00.hex_82.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLLines
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open PositivityTheory PositivityTheory.RL
variable {R S : ℕ} {β : Type} [Fintype β] [DecidableEq β]
theorem solution {M : Matrix β β ℂ} {C : Matrix β (Ix R S) ℂ} (h : IsFrame M C) :
    ∃ C' : Matrix (Ix R S) β ℂ, C * C' = 1 ∧ C' * C = 1 := by
  obtain ⟨h1, A', hA⟩ := h
  have hc1 : Fintype.card β ≤ Fintype.card (Ix R S) := by
    have := Matrix.rank_mul_le_left C A'
    rw [hA, Matrix.rank_one] at this
    exact this.trans (Matrix.rank_le_card_width C)
  have hJ : Jm R S * Jm R S = 1 := by
    simp [Jm, Formalism.UG.Jpq, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]
  have hc2 : Fintype.card (Ix R S) ≤ Fintype.card β := by
    have hu : IsUnit (Jm R S) := ⟨⟨Jm R S, Jm R S, hJ, hJ⟩, rfl⟩
    have := Matrix.rank_mul_le_left (Cᵀ * M) (C.map star)
    rw [h1, Matrix.rank_of_isUnit _ hu] at this
    exact this.trans ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _))
  obtain e := Fintype.equivOfCardEq (le_antisymm hc1 hc2)
  exact ⟨A', hA, (Matrix.mul_eq_one_comm_of_equiv e).1 hA⟩
