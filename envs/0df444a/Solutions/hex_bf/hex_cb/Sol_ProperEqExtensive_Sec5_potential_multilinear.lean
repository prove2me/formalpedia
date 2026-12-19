-- Prove2me | solution 1 for ProperEqExtensive.Sec5.potential_multilinear
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:59:59.017666+00:00
-- url     : https://prove2.me/submissions/2a5e654f-1ef8-407d-8241-c8459237e2a0

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

namespace ProperEqExtensive.PML

open ProperEqExtensive Classical

variable {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]

/-- Sums of `∏ w_j(s_j) · F(s)` with `F` blind to coordinate `i` depend on `w_i` only through
its total mass. -/
lemma sum_blind (i : ι) (F : (∀ j, S j) → ℝ) (hF : ∀ s c, F (Function.update s i c) = F s)
    (w : ∀ j, S j → ℝ) (c0 : S i) :
    ∑ s : (∀ j, S j), (∏ j, w j (s j)) * F s =
      (∑ c, w i c) * ∑ r : (∀ j : {j // j ≠ i}, S j),
        (∏ j : {j // j ≠ i}, w j (r j)) * F ((Equiv.piSplitAt i S).symm (c0, r)) := by
  set e := Equiv.piSplitAt i S
  rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hupd : e.symm (c, r) = Function.update (e.symm (c0, r)) i c := by
    funext j
    by_cases h : j = i
    · subst h; simp [e, Equiv.piSplitAt_symm_apply]
    · simp [e, Equiv.piSplitAt_symm_apply, h, Function.update_of_ne h]
  have hprod : ∏ j, w j (e.symm (c, r) j) = w i c * ∏ j : {j // j ≠ i}, w j (r j) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => j = i)]
    congr 1
    · have : ∀ j : {j // j = i}, w j (e.symm (c, r) j) = w i c := by
        rintro ⟨j, rfl⟩; simp [e, Equiv.piSplitAt_symm_apply]
      rw [Finset.prod_congr rfl (fun j _ => this j)]
      simp
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [e, Equiv.piSplitAt_symm_apply, j.2]
  rw [hprod, hupd, hF]; ring

theorem main (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (i : ι) (w : ∀ j, S j → ℝ) (v : S i → ℝ) (hv : ∑ c, v c = ∑ c, w i c) :
    G.expUtil i (Function.update w i v) - G.expUtil i w =
      (∑ s : (∀ j, S j), (∏ j, Function.update w i v j (s j)) * Φ s) -
        ∑ s : (∀ j, S j), (∏ j, w j (s j)) * Φ s := by
  by_cases hne : IsEmpty (S i)
  · have : IsEmpty (∀ j, S j) := ⟨fun s => hne.false (s i)⟩
    unfold NFGame.expUtil; simp
  rw [not_isEmpty_iff] at hne
  obtain ⟨c0⟩ := hne
  set F : (∀ j, S j) → ℝ := fun s => G.u i s - Φ s
  have hF : ∀ s c, F (Function.update s i c) = F s := fun s c => by
    simp only [F]; linarith [hpot i s c]
  have key : ∑ s : (∀ j, S j), (∏ j, Function.update w i v j (s j)) * F s =
      ∑ s : (∀ j, S j), (∏ j, w j (s j)) * F s := by
    rw [sum_blind i F hF _ c0, sum_blind i F hF _ c0]
    have hj : ∀ j : {j // j ≠ i}, Function.update w i v j = w j := fun j =>
      Function.update_of_ne j.2 _ _
    simp only [Function.update_self, hv, hj]
  unfold NFGame.expUtil
  simp only [F, mul_sub, Finset.sum_sub_distrib] at key
  linarith

end ProperEqExtensive.PML

open ProperEqExtensive Classical in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (Φ : (∀ i, S i) → ℝ)
    (hpot : ∀ i s a, G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s)
    (i : ι) (w : ∀ j, S j → ℝ) (v : S i → ℝ) (hv : ∑ c, v c = ∑ c, w i c) :
    G.expUtil i (Function.update w i v) - G.expUtil i w =
      (∑ s : (∀ j, S j), (∏ j, Function.update w i v j (s j)) * Φ s) -
        ∑ s : (∀ j, S j), (∏ j, w j (s j)) * Φ s :=
  ProperEqExtensive.PML.main G Φ hpot i w v hv
