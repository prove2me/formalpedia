-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectEq_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:47:56.315916+00:00
-- url     : https://prove2.me/submissions/df09095d-6b96-40b5-8ae1-c53d54ca82cf

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

theorem expUtil_continuous (G : NFGame ι S) (i : ι) : Continuous (fun π : ∀ j, S j → ℝ => G.expUtil i π) := by
  unfold NFGame.expUtil
  fun_prop

theorem devUtil_continuous (G : NFGame ι S) (i : ι) (a : S i) :
    Continuous (fun π : ∀ j, S j → ℝ => G.devUtil i a π) := by
  unfold NFGame.devUtil
  classical
  exact (expUtil_continuous G i).comp (continuous_id.update i continuous_const)

theorem perfectEq_support' (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) (i : ι) (a b : S i)
    (hlt : G.devUtil i a πs < G.devUtil i b πs) : πs i a = 0 := by
  obtain ⟨πt, εt, -, hε, hlim, hπt⟩ := h
  have hca : Tendsto (fun t => πt t i a) atTop (𝓝 (πs i a)) :=
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim i) a
  have hd : Tendsto (fun t => G.devUtil i b (πt t) - G.devUtil i a (πt t)) atTop
      (𝓝 (G.devUtil i b πs - G.devUtil i a πs)) :=
    (((devUtil_continuous G i b).tendsto πs).comp hlim).sub
      (((devUtil_continuous G i a).tendsto πs).comp hlim)
  have hle : ∀ᶠ t in atTop, πt t i a ≤ εt t := by
    filter_upwards [hd.eventually (lt_mem_nhds (sub_pos.2 hlt))] with t ht
    exact (hπt t i).2 a b (by simpa using ht)
  have h1 : πs i a ≤ 0 := le_of_tendsto_of_tendsto hca hε hle
  have h2 : 0 ≤ πs i a := ge_of_tendsto hca (Eventually.of_forall fun t => ((hπt t i).1.1 a).le)
  linarith

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) (i : ι) (a b : S i)
    (hlt : G.devUtil i a πs < G.devUtil i b πs) : πs i a = 0 :=
  ProperEqExtensive.Sec2.perfectEq_support' G πs h i a b hlt
