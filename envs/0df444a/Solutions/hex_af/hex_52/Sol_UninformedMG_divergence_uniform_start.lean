-- Prove2me | solution 1 for UninformedMG.divergence_uniform_start
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:32:50.557868+00:00
-- url     : https://prove2.me/submissions/568fde49-665d-4f03-b347-6dbfa38ea1b1

import Mathlib
import Definitions.hex_d2.hex_d7.Def_UninformedMG_grid
import Definitions.hex_08.hex_ae.Def_UninformedMG_divRes

section
namespace UninformedMG

open GraphAlignment.Impossible

namespace Dev.DivUnif

lemma kl_unif_le {ι : Type} [Fintype ι] [Nonempty ι] (x : ι → ℝ) (hx : x ∈ stdSimplex ℝ ι)
    (A : ℕ) (hA : Fintype.card ι ≤ A) :
    kl x (fun _ => 1 / (Fintype.card ι : ℝ)) ≤ Real.log A := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hlog : Real.log (Fintype.card ι) ≤ Real.log A :=
    Real.log_le_log hn (by exact_mod_cast hA)
  have key : ∀ a, x a * Real.log (x a / (1 / (Fintype.card ι : ℝ))) ≤
      x a * Real.log (Fintype.card ι) := by
    intro a
    have h0 : 0 ≤ x a := hx.1 a
    have h1 : x a ≤ 1 := by
      have := Finset.single_le_sum (f := x) (fun i _ => hx.1 i) (Finset.mem_univ a)
      linarith [hx.2]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have e : x a / (1 / (Fintype.card ι : ℝ)) = x a * Fintype.card ι := by
        field_simp
      rw [e, Real.log_mul h.ne' hn.ne', mul_add]
      have : x a * Real.log (x a) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)
      linarith
  calc kl x _ = ∑ a, x a * Real.log (x a / (1 / (Fintype.card ι : ℝ))) := rfl
    _ ≤ ∑ a, x a * Real.log (Fintype.card ι) := Finset.sum_le_sum fun a _ => key a
    _ = Real.log (Fintype.card ι) := by rw [← Finset.sum_mul, hx.2, one_mul]
    _ ≤ _ := hlog

end Dev.DivUnif

theorem chk_divergence_uniform_start {H K : ℕ} (hH : 2 ≤ H) (hK : 1 ≤ K) (G : Game H) (A : ℕ)
    (hA : ∀ h, Fintype.card (G.Act h) ≤ A)
    (v : (grid G K).C) (x : LPolicy G) (hx : IsLPolicy G x) :
    divRes (grid G K) (cmpW (grid G K) v) (cmpPi (grid G K) x) (unifW (grid G K))
        (unifPi (grid G K)) ≤
      (H : ℝ) * Real.log (Fintype.card (grid G K).C) + (G.numStates : ℝ) * Real.log A := by
  have hN : (0 : ℝ) < Fintype.card (grid G K).C := by exact_mod_cast Fintype.card_pos
  have h1 : kl (cmpW (grid G K) v) (unifW (grid G K)) = Real.log (Fintype.card (grid G K).C) := by
    unfold kl cmpW unifW
    rw [Finset.sum_eq_single v]
    · simp [Real.log_inv]
    · intro b _ hb; simp [hb]
    · simp
  have h3 : ∀ (h : Fin H) (s : G.St h.castSucc),
      ∑ v', cmpW (grid G K) v v' * kl (cmpPi (grid G K) x h s v') (unifPi (grid G K) h s v')
        ≤ Real.log A := by
    intro h s
    rw [Finset.sum_eq_single v]
    · have := Dev.DivUnif.kl_unif_le (x h s) (hx h s) A (hA h)
      have e : kl (cmpPi (grid G K) x h s v) (unifPi (grid G K) h s v) =
          kl (x h s) (fun _ => 1 / (Fintype.card (G.Act h) : ℝ)) := rfl
      simpa [cmpW, e] using this
    · intro b _ hb; simp [cmpW, hb]
    · simp
  unfold divRes
  rw [h1]
  have h4 : ∑ h : Fin H, ∑ s, ∑ v', cmpW (grid G K) v v' *
      kl (cmpPi (grid G K) x h s v') (unifPi (grid G K) h s v') ≤
      ∑ h : Fin H, ∑ s : G.St h.castSucc, Real.log A :=
    Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun s _ => h3 h s
  have h5 : ∑ h : Fin H, ∑ s : G.St h.castSucc, Real.log A = (G.numStates : ℝ) * Real.log A := by
    simp [Game.numStates, Finset.sum_mul]
  linarith

end UninformedMG
end

theorem solution : type_of% @UninformedMG.chk_divergence_uniform_start := @UninformedMG.chk_divergence_uniform_start
