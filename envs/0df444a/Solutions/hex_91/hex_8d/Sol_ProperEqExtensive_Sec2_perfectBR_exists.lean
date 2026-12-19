-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectBR_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:46:38.165482+00:00
-- url     : https://prove2.me/submissions/0abfabd9-2bc8-4487-8a22-ffcd27943d2d

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_21.hex_cb.Thm_ProperEqExtensive_Sec2_properBR_exists

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

theorem epsProperBR_imp_epsPerfectBR'' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (i : ι) (π : ∀ j, S j → ℝ) (h : G.IsEpsProperBR ε i π) :
    G.IsEpsPerfectBR ε i π := by
  obtain ⟨⟨hpos, hsum⟩, hprop⟩ := h
  refine ⟨⟨hpos, hsum⟩, fun a a' hlt => ?_⟩
  have h1 := hprop a a' hlt
  have hle1 : π i a' ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun b _ => (hpos b).le) (Finset.mem_univ a')
  by_cases hε : 0 ≤ ε
  · calc π i a ≤ ε * π i a' := h1
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hle1 hε
      _ = ε := mul_one ε
  · exfalso
    have : ε * π i a' < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hε) (hpos a')
    linarith [hpos a]

theorem perfectBR_exists' {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (i : ι) [Nonempty (S i)] (π : ∀ j, S j → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : S i → ℝ, G.IsEpsPerfectBR ε i (Function.update π i p) := by
  obtain ⟨p, hp⟩ := properBR_exists G i π ε hε
  exact ⟨p, epsProperBR_imp_epsPerfectBR'' G ε i _ hp⟩

end ProperEqExtensive.Sec2

open ProperEqExtensive NFGame in
theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (i : ι) [Nonempty (S i)] (π : ∀ j, S j → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ p : S i → ℝ, G.IsEpsPerfectBR ε i (Function.update π i p) :=
  ProperEqExtensive.Sec2.perfectBR_exists' G i π ε hε
