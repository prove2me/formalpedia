-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectEq_isMixed
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:04:27.386366+00:00
-- url     : https://prove2.me/submissions/015cccee-3463-4933-938c-dc9d9b57e81a

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_isMixed' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) : NFGame.IsMixedProfile πs := by
  obtain ⟨πt, εt, -, -, hlim, hπt⟩ := h
  intro i
  have hc : ∀ s, Tendsto (fun t => πt t i s) atTop (𝓝 (πs i s)) := fun s =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) s
  refine ⟨fun s => ge_of_tendsto (hc s) (Eventually.of_forall fun t => ((hπt t i).1.1 s).le), ?_⟩
  have h1 : Tendsto (fun t => ∑ s, πt t i s) atTop (𝓝 (∑ s, πs i s)) :=
    tendsto_finsetSum _ fun s _ => hc s
  have h2 : (fun t => ∑ s, πt t i s) = fun _ => (1 : ℝ) := funext fun t => (hπt t i).1.2
  rw [h2] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) : NFGame.IsMixedProfile πs :=
  ProperEqExtensive.Sec2.perfectEq_isMixed' G πs h
