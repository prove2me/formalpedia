-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectEq_not_properEq
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:53:42.987086+00:00
-- url     : https://prove2.me/submissions/7744592d-7321-4d2b-bb20-8b8199e96302

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive NFGame

/-- Myerson's payoff matrix (rows/columns `0,1,2`), shared by both players. -/
def myA : Fin 3 → Fin 3 → ℝ := ![![1, 0, -9], ![0, 0, -7], ![-9, -7, -7]]

noncomputable def myG : NFGame (Fin 2) (fun _ => Fin 3) := ⟨fun _ s => myA (s 0) (s 1)⟩

theorem my_exp (π : ∀ _ : Fin 2, Fin 3 → ℝ) (i : Fin 2) :
    myG.expUtil i π = ∑ a, ∑ b, π 0 a * π 1 b * myA a b := by
  unfold NFGame.expUtil
  have h := (Fintype.sum_equiv (piFinTwoEquiv fun _ => Fin 3)
    (fun s => (∏ j, π j (s j)) * myA (s 0) (s 1))
    (fun p => π 0 p.1 * π 1 p.2 * myA p.1 p.2)
    (by intro s; simp [Fin.prod_univ_two])).trans (Fintype.sum_prod_type _)
  convert h using 2
  · congr 1; exact Subsingleton.elim _ _
  · rfl

theorem my_dev0 (π : ∀ _ : Fin 2, Fin 3 → ℝ) (a : Fin 3) :
    myG.devUtil 0 a π = π 1 0 * myA a 0 + π 1 1 * myA a 1 + π 1 2 * myA a 2 := by
  unfold NFGame.devUtil
  rw [my_exp]
  simp [Function.update, pureMixed, Fin.sum_univ_three]

theorem my_dev1 (π : ∀ _ : Fin 2, Fin 3 → ℝ) (b : Fin 3) :
    myG.devUtil 1 b π = π 0 0 * myA 0 b + π 0 1 * myA 1 b + π 0 2 * myA 2 b := by
  unfold NFGame.devUtil
  rw [my_exp]
  simp [Function.update, pureMixed, Fin.sum_univ_three]


/-- The `ε(t)`-perfect profiles `(δ, 1-2δ, δ)` for both players, `δ = 1/(4(t+1))`. -/
noncomputable def myδ (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1) / 4

noncomputable def myπ (t : ℕ) : ∀ _ : Fin 2, Fin 3 → ℝ := fun _ => ![myδ t, 1 - 2 * myδ t, myδ t]

theorem myδ_pos (t : ℕ) : 0 < myδ t := by unfold myδ; positivity

theorem myδ_le (t : ℕ) : myδ t ≤ 1 / 4 := by
  unfold myδ
  have : 1 / ((t : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; have := (Nat.cast_nonneg t : (0 : ℝ) ≤ t); linarith
  linarith

theorem my_perfect (t : ℕ) : myG.IsEpsPerfectEq (myδ t) (myπ t) := by
  have hp := myδ_pos t
  have hl := myδ_le t
  intro i
  refine ⟨⟨fun a => ?_, ?_⟩, fun a a' h => ?_⟩
  · fin_cases a <;> simp [myπ] <;> linarith
  · simp [myπ, Fin.sum_univ_three]; ring
  · fin_cases i <;> fin_cases a <;> simp [myπ] <;>
      (fin_cases a' <;> simp [my_dev0, my_dev1, myπ, myA] at h <;> linarith)

theorem perfectEq_not_properEq' :
    ∃ (G : NFGame (Fin 2) (fun _ => Fin 3)) (πs : ∀ _ : Fin 2, Fin 3 → ℝ),
      G.IsPerfectEq πs ∧ ¬ G.IsProperEq πs := by
  refine ⟨myG, fun _ => ![0, 1, 0], ⟨myπ, myδ, myδ_pos, ?_, ?_, my_perfect⟩, ?_⟩
  · have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (4 : ℝ)
    unfold myδ; simpa using this
  · have hδ : Tendsto myδ atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat).div_const (4 : ℝ)
      unfold myδ; simpa using this
    refine tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => ?_
    fin_cases a
    · simpa [myπ] using hδ
    · have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ.const_mul 2)
      simpa [myπ] using this
    · simpa [myπ] using hδ
  · rintro ⟨πt, εt, hpos, hε, hπ, hp⟩
    have h1 : Tendsto (fun t => πt t 0 1) atTop (𝓝 1) := by
      have := ((continuous_apply (1 : Fin 3)).tendsto _).comp
        (((continuous_apply (0 : Fin 2)).tendsto _).comp hπ)
      simpa [Function.comp_def] using this
    have e1 : ∀ᶠ t in atTop, εt t < 1 / 4 := hε.eventually (gt_mem_nhds (by norm_num))
    have e2 : ∀ᶠ t in atTop, 1 / 2 < πt t 0 1 := h1.eventually (lt_mem_nhds (by norm_num))
    obtain ⟨t, ht1, ht2⟩ := (e1.and e2).exists
    set ε := εt t
    have hε0 := hpos t
    obtain ⟨⟨pp, ps⟩, o0⟩ := hp t 0
    obtain ⟨⟨qp, qs⟩, o1⟩ := hp t 1
    rw [Fin.sum_univ_three] at ps qs
    have p0 := pp 0; have p1 := pp 1; have p2 := pp 2
    have q0 := qp 0; have q1 := qp 1; have q2 := qp 2
    -- D (strategy 2) is strictly worse than M (strategy 1) for both players
    have a1 : πt t 0 2 ≤ ε * πt t 0 1 :=
      o0 2 1 (by simp [my_dev0, myA]; nlinarith)
    have a2 : πt t 1 2 ≤ ε * πt t 1 1 :=
      o1 2 1 (by simp [my_dev1, myA]; nlinarith)
    -- hence R (2) is strictly worse than L (0) for player 1
    have a3 : πt t 1 2 ≤ ε * πt t 1 0 :=
      o1 2 0 (by simp [my_dev1, myA]; nlinarith)
    -- hence M (1) is strictly worse than U (0) for player 0
    have a4 : πt t 0 1 ≤ ε * πt t 0 0 :=
      o0 1 0 (by simp [my_dev0, myA]; nlinarith)
    nlinarith

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution :
    ∃ (G : NFGame (Fin 2) (fun _ => Fin 3)) (πs : ∀ _ : Fin 2, Fin 3 → ℝ),
      G.IsPerfectEq πs ∧ ¬ G.IsProperEq πs :=
  ProperEqExtensive.Sec2.perfectEq_not_properEq'
