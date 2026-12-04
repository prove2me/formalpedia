-- Prove2me | solution 1 for LefebvreLemmas.comb_four_mul_card_edgeFinset_le_sq_of_two_coloring
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:28:58.117572+00:00
-- url     : https://prove2.me/submissions/eb663d63-1e4b-4e5d-98e3-ba481e85ce73

import Mathlib

set_option autoImplicit false
theorem solution (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (col : Fin n → Bool)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by
  let f : Fin n → Fin 2 := fun v => if col v then 1 else 0
  have hc : G.Colorable 2 := by
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro u v e
    have h := hcol u v e
    cases hu : col u <;> cases hv : col v <;> simp_all [f]
  have h := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) (hc.cliqueFree (show 2 < 3 by decide))
  have hm : (n % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt n (by decide))
  norm_num [Fintype.card_fin, hm] at h
  omega
