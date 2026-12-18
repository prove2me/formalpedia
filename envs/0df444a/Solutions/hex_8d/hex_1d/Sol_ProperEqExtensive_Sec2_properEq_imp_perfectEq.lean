-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properEq_imp_perfectEq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:58:26.412205+00:00
-- url     : https://prove2.me/submissions/baedbd1b-e489-4334-9d22-2d8b54bb8a56

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

theorem epsProperBR_imp_epsPerfectBR {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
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

theorem properEq_imp_perfectEq' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsProperEq πs) : G.IsPerfectEq πs := by
  obtain ⟨πt, εt, hpos, hε, hπ, hp⟩ := h
  exact ⟨πt, εt, hpos, hε, hπ, fun t i => epsProperBR_imp_epsPerfectBR G _ i _ (hp t i)⟩

end ProperEqExtensive.Sec2

open ProperEqExtensive NFGame in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsProperEq πs) : G.IsPerfectEq πs :=
  ProperEqExtensive.Sec2.properEq_imp_perfectEq' G πs h

