-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectBR_not_properBR
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:12:28.715094+00:00
-- url     : https://prove2.me/submissions/12e3bf79-0b2a-42f4-981a-a207e0def874

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

/-- One player, three pure strategies `0,1,2` with utilities `0,-1,-2`. -/
noncomputable def npGame : NFGame Unit (fun _ => Fin 3) := ⟨fun _ s => -((s () : ℕ) : ℝ)⟩

noncomputable def npStrat (ε : ℝ) : ∀ _ : Unit, Fin 3 → ℝ := fun _ => ![1 - ε, ε / 2, ε / 2]

theorem np_dev (π : ∀ _ : Unit, Fin 3 → ℝ) (a : Fin 3) :
    npGame.devUtil () a π = -((a : ℕ) : ℝ) := by
  classical
  unfold NFGame.devUtil NFGame.expUtil
  have key2 : ∑ b : Fin 3, (if b = a then (1 : ℝ) else 0) * -((b : ℕ) : ℝ) = -((a : ℕ) : ℝ) := by
    rw [Fin.sum_univ_three]; fin_cases a <;> simp
  rw [← key2]
  refine Finset.sum_nbij' (fun s => s ()) (fun b => fun _ => b) (by simp) (by simp)
    (by intro s _; funext u; rfl) (by simp) ?_
  intro s _
  simp [npGame, pureMixed, Function.update]

theorem perfectBR_not_properBR' (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (S : Unit → Type) (_ : ∀ i, Fintype (S i)) (G : NFGame Unit S) (π : ∀ j, S j → ℝ),
      G.IsEpsPerfectBR ε () π ∧ ¬ G.IsEpsProperBR ε () π := by
  refine ⟨fun _ => Fin 3, inferInstance, npGame, npStrat ε, ⟨⟨fun a => ?_, ?_⟩, fun a a' h => ?_⟩, ?_⟩
  · fin_cases a <;> simp [npStrat] <;> linarith
  · simp [npStrat, Fin.sum_univ_three]; ring
  · rw [np_dev, np_dev] at h
    fin_cases a <;> fin_cases a' <;> (try norm_num at h) <;> (try simp [npStrat]) <;> (try linarith)
  · rintro ⟨-, hp⟩
    have := hp 2 1 (by rw [np_dev, np_dev]; norm_num)
    simp [npStrat] at this
    nlinarith
end ProperEqExtensive.Sec2

open ProperEqExtensive NFGame in
theorem solution (ε : ℝ) (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (S : Unit → Type) (_ : ∀ i, Fintype (S i)) (G : NFGame Unit S) (π : ∀ j, S j → ℝ),
      G.IsEpsPerfectBR ε () π ∧ ¬ G.IsEpsProperBR ε () π :=
  ProperEqExtensive.Sec2.perfectBR_not_properBR' ε h0 h1
