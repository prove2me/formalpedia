-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectEq_imp_nash
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:06:14.750585+00:00
-- url     : https://prove2.me/submissions/7ff2d14e-0631-438c-913d-43d883da89fb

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

theorem expUtil_eq_sum_dev (G : NFGame ι S) (i : ι) (π : ∀ j, S j → ℝ) :
    G.expUtil i π = ∑ a, π i a * G.devUtil i a π := by
  classical
  unfold NFGame.devUtil NFGame.expUtil
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (s i)]
  · rw [← mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self, pureMixed, if_true]
    rw [one_mul]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · intro b _ hb
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp [pureMixed, Ne.symm hb]
  · simp

theorem perfectEq_imp_nash' (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) :
    G.IsNash πs := by
  obtain ⟨πt, εt, hpos, hε, hπ, hp⟩ := h
  have hcoord : ∀ j b, Tendsto (fun t => πt t j b) atTop (𝓝 (πs j b)) := fun j b =>
    tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hπ j) b
  have hmixed : IsMixedProfile πs := by
    intro j
    refine ⟨fun b => ge_of_tendsto (hcoord j b) (Eventually.of_forall fun t => ((hp t j).1.1 b).le), ?_⟩
    have hs : Tendsto (fun t => ∑ b, πt t j b) atTop (𝓝 (∑ b, πs j b)) := tendsto_finsetSum _ fun b _ => hcoord j b
    have : (fun t => ∑ b, πt t j b) = fun _ => (1 : ℝ) := funext fun t => (hp t j).1.2
    rw [this] at hs
    exact tendsto_nhds_unique hs tendsto_const_nhds
  refine ⟨hmixed, fun i a => ?_⟩
  -- every pure strategy in the support of πs i is optimal at πs
  have hopt : ∀ b, 0 < πs i b → ∀ c, G.devUtil i c πs ≤ G.devUtil i b πs := by
    intro b hb c
    by_contra hlt
    push Not at hlt
    have hev : ∀ᶠ t in atTop, G.devUtil i b (πt t) < G.devUtil i c (πt t) := by
      have h1 := ((devUtil_continuous G i c).continuousAt.tendsto.comp hπ)
      have h2 := ((devUtil_continuous G i b).continuousAt.tendsto.comp hπ)
      have := (h2.sub h1)
      have hneg : G.devUtil i b πs - G.devUtil i c πs < 0 := by linarith
      filter_upwards [this.eventually (gt_mem_nhds hneg)] with t ht
      simp only [Function.comp] at ht
      linarith
    have hle : ∀ᶠ t in atTop, πt t i b ≤ εt t := hev.mono fun t ht => (hp t i).2 b c ht
    have := le_of_tendsto_of_tendsto (hcoord i b) hε hle
    linarith
  rw [expUtil_eq_sum_dev]
  calc G.devUtil i a πs = ∑ b, πs i b * G.devUtil i a πs := by
        rw [← Finset.sum_mul, (hmixed i).2, one_mul]
    _ ≤ ∑ b, πs i b * G.devUtil i b πs := by
        refine Finset.sum_le_sum fun b _ => ?_
        rcases ((hmixed i).1 b).lt_or_eq with hb | hb
        · exact mul_le_mul_of_nonneg_left (hopt b hb a) hb.le
        · rw [← hb]; simp

end ProperEqExtensive.Sec2

open ProperEqExtensive NFGame in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (πs : ∀ j, S j → ℝ) (h : G.IsPerfectEq πs) : G.IsNash πs :=
  ProperEqExtensive.Sec2.perfectEq_imp_nash' G πs h
