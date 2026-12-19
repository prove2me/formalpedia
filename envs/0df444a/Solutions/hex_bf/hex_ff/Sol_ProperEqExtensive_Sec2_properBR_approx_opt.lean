-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properBR_approx_opt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:02:31.171009+00:00
-- url     : https://prove2.me/submissions/c6fa2581-7e90-4425-91f9-d0e667a87464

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


theorem properBR_approx_opt' (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsProperBR ε i π) (a₀ : S i) :
    G.devUtil i a₀ π - ε * ∑ a, |G.devUtil i a₀ π - G.devUtil i a π| ≤ G.expUtil i π := by
  obtain ⟨⟨hpos, hsum⟩, hord⟩ := hπ
  have hw0 : π i a₀ ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun a _ => (hpos a).le) (Finset.mem_univ a₀)
  have key : G.devUtil i a₀ π - G.expUtil i π =
      ∑ a, π i a * (G.devUtil i a₀ π - G.devUtil i a π) := by
    rw [expUtil_eq_sum_dev G i π]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
  have hterm : ∀ a ∈ (Finset.univ : Finset (S i)),
      π i a * (G.devUtil i a₀ π - G.devUtil i a π) ≤ ε * |G.devUtil i a₀ π - G.devUtil i a π| := by
    intro a _
    by_cases hlt : G.devUtil i a π < G.devUtil i a₀ π
    · have h1 : π i a ≤ ε := (hord a a₀ hlt).trans (by nlinarith [hpos a₀])
      rw [abs_of_pos (sub_pos.2 hlt)]
      exact mul_le_mul_of_nonneg_right h1 (sub_pos.2 hlt).le
    · push Not at hlt
      have : π i a * (G.devUtil i a₀ π - G.devUtil i a π) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hpos a).le (by linarith)
      exact this.trans (mul_nonneg hε (abs_nonneg _))
  have := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at this
  linarith

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (ε : ℝ) (hε : 0 ≤ ε) (i : ι) (π : ∀ j, S j → ℝ)
    (hπ : G.IsEpsProperBR ε i π) (a₀ : S i) :
    G.devUtil i a₀ π - ε * ∑ a, |G.devUtil i a₀ π - G.devUtil i a π| ≤ G.expUtil i π :=
  ProperEqExtensive.Sec2.properBR_approx_opt' G ε hε i π hπ a₀
