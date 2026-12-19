-- Prove2me | solution 1 for ProperEqExtensive.Sec5.no_pure_proper_without_potential
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:38:23.87126+00:00
-- url     : https://prove2.me/submissions/b9b084bb-2643-4f64-ab9a-e7dfab62c1c3

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game
import Theorems.hex_8d.hex_1d.Thm_ProperEqExtensive_Sec2_properEq_imp_perfectEq
import Theorems.hex_ad.hex_30.Thm_ProperEqExtensive_Sec2_perfectEq_imp_nash

namespace ProperEqExtensive.MPN

open ProperEqExtensive NFGame Classical

/-- Matching pennies: player 0 wins on a match, player 1 on a mismatch. -/
noncomputable def mp : NFGame (Fin 2) (fun _ => Fin 2) :=
  ⟨fun i s => if i = 0 then (if s 0 = s 1 then 1 else -1) else (if s 0 = s 1 then -1 else 1)⟩

lemma exp_pure {S : Fin 2 → Type} [∀ i, Fintype (S i)] (G : NFGame (Fin 2) S) (i : Fin 2)
    (s : ∀ j, S j) : G.expUtil i (fun j => pureMixed (s j)) = G.u i s := by
  unfold NFGame.expUtil
  rw [Finset.sum_eq_single s]
  · simp [pureMixed]
  · intro t _ ht
    obtain ⟨j, hj⟩ : ∃ j, t j ≠ s j := by
      by_contra h; push_neg at h; exact ht (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pureMixed, hj]), zero_mul]
  · simp

lemma upd_pure {ι : Type} [inst : DecidableEq ι] {S : ι → Type} (s : ∀ j, S j) (i : ι) (a : S i) :
    Function.update (fun j => pureMixed (s j)) i (pureMixed a) =
      fun j => pureMixed (Function.update s i a j) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Function.update_of_ne h]

theorem main : ∃ G : NFGame (Fin 2) (fun _ => Fin 2),
      ¬ (∃ Φ : (Fin 2 → Fin 2) → ℝ, ∀ i s a,
          G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) ∧
      ∀ s : Fin 2 → Fin 2, ¬ G.IsProperEq (fun i => pureMixed (s i)) := by
  refine ⟨mp, ?_, fun s hs => ?_⟩
  · rintro ⟨Φ, hΦ⟩
    -- the four-cycle of unilateral deviations has nonzero total gain
    have e1 : Function.update (![0, 0] : Fin 2 → Fin 2) 0 1 = ![1, 0] := by
      funext j; fin_cases j <;> rfl
    have e2 : Function.update (![1, 0] : Fin 2 → Fin 2) 1 1 = ![1, 1] := by
      funext j; fin_cases j <;> rfl
    have e3 : Function.update (![1, 1] : Fin 2 → Fin 2) 0 0 = ![0, 1] := by
      funext j; fin_cases j <;> rfl
    have e4 : Function.update (![0, 1] : Fin 2 → Fin 2) 1 0 = ![0, 0] := by
      funext j; fin_cases j <;> rfl
    have h1 := hΦ 0 ![0, 0] 1
    have h2 := hΦ 1 ![1, 0] 1
    have h3 := hΦ 0 ![1, 1] 0
    have h4 := hΦ 1 ![0, 1] 0
    rw [e1] at h1; rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
    simp [mp] at h1 h2 h3 h4
    linarith
  · have hN := Sec2.perfectEq_imp_nash mp _ (Sec2.properEq_imp_perfectEq mp _ hs)
    have key : ∀ i a, mp.u i (Function.update s i a) ≤ mp.u i s := by
      intro i a
      have := hN.2 i a
      unfold NFGame.devUtil at this
      rw [upd_pure (inst := fun a b => propDecidable (a = b)), exp_pure, exp_pure] at this
      convert this using 3
    obtain ⟨x, y, rfl⟩ : ∃ x y : Fin 2, s = ![x, y] :=
      ⟨s 0, s 1, by funext j; fin_cases j <;> rfl⟩
    have h0 := key 0 y
    have h1 := key 1 (x + 1)
    fin_cases x <;> fin_cases y <;> simp [mp] at h0 h1 <;> linarith

end ProperEqExtensive.MPN

open ProperEqExtensive Classical in
theorem solution : ∃ G : NFGame (Fin 2) (fun _ => Fin 2),
      ¬ (∃ Φ : (Fin 2 → Fin 2) → ℝ, ∀ i s a,
          G.u i (Function.update s i a) - G.u i s = Φ (Function.update s i a) - Φ s) ∧
      ∀ s : Fin 2 → Fin 2, ¬ G.IsProperEq (fun i => pureMixed (s i)) :=
  ProperEqExtensive.MPN.main
