-- Prove2me | solution 1 for LowDepthPRF.lemma_3_21
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T22:08:27.652917+00:00
-- url     : https://prove2.me/submissions/6610727e-0930-49cd-950d-f2180e1847da

import Mathlib
import Definitions.hex_8d.hex_02.Def_LowDepthPRF_AlmostRandom

namespace LowDepthPRF.L321

open LowDepthPRF

theorem bigXor_split {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    bigXor v = xor (v i) (bigXor (Function.update v i false)) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    have key : ∀ w : Fin (n + 1) → Bool, bigXor w = xor (w 0) (bigXor (Fin.tail w)) := by
      intro w; simp [bigXor, List.ofFn_succ]; rfl
    rw [key v, key (Function.update v i false)]
    cases i using Fin.cases with
    | zero => simp [Fin.tail_update_zero]
    | succ j =>
      rw [Fin.tail_update_succ, Function.update_of_ne (Fin.succ_ne_zero j).symm, ih (Fin.tail v) j]
      simp only [Fin.tail]
      rw [Bool.xor_left_comm]

theorem card_filter_eq {Ω : Type} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    ((Finset.univ.filter P).card : ℝ) = uprob P * Fintype.card Ω := by
  classical
  unfold uprob
  have hs : (Finset.univ.filter P) =
      @Finset.filter _ P (fun _ => Classical.propDecidable _) Finset.univ := by
    ext; simp
  rw [hs]
  rcases eq_or_ne (Fintype.card Ω : ℝ) 0 with h0 | h0
  · have hle := @Finset.card_le_univ _ _
      (@Finset.filter _ P (fun _ => Classical.propDecidable _) Finset.univ)
    have : (Fintype.card Ω) = 0 := by exact_mod_cast h0
    rw [h0, mul_zero]; exact_mod_cast (by omega : _ = 0)
  · rw [div_mul_cancel₀ _ h0]

end LowDepthPRF.L321

open LowDepthPRF LowDepthPRF.L321 in
theorem solution {R AUX X : Type} [Fintype R] [Fintype AUX] {b : ℕ}
    (F : R → AUX → X → (Fin b → Bool)) (q n : ℕ) (hn : 1 ≤ n) (ε : ℝ)
    (hF : AlmostRandom F q ε) : AlmostRandom (sumAR F n) q (ε ^ n) := by
  classical
  obtain ⟨BAD, hmono, hB⟩ := hF
  refine ⟨{p | ∀ i, (p.1, p.2 i) ∈ BAD}, ?_, ?_⟩
  · intro S aux h S' hS i
    exact hmono S (aux i) (h i) S' hS
  intro q' hq' x hx
  obtain ⟨hprob, hunif⟩ := hB q' hq' x hx
  refine ⟨?_, ?_⟩
  · have hn0 : n ≠ 0 := by omega
    have h0 : 0 ≤ uprob (fun aux : AUX => (Set.range x, aux) ∈ BAD) := by
      unfold uprob; positivity
    refine lt_of_eq_of_lt ?_ (pow_lt_pow_left₀ hprob h0 hn0)
    unfold uprob
    rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow, Fintype.card_pi_const,
      ← Fintype.card_piFinset_const]
    congr 3
    ext a
    simp [Fintype.mem_piFinset]
  · intro aux hnot y
    simp only [Set.mem_ofPred_eq, not_forall] at hnot
    obtain ⟨i0, hi0⟩ := hnot
    set e := Equiv.funSplitAt i0 R
    let c : ({j // j ≠ i0} → R) → Fin q' → Fin b → Bool := fun s k j =>
      bigXor (fun i => if h : i = i0 then false else F (s ⟨i, h⟩) (aux i) (x k) j)
    have key : ∀ a s, (∀ k, sumAR F n (e.symm (a, s)) aux (x k) = y k) ↔
        ∀ k, F a (aux i0) (x k) = fun j => xor (y k j) (c s k j) := by
      intro a s
      refine forall_congr' fun k => ?_
      rw [funext_iff, funext_iff]
      refine forall_congr' fun j => ?_
      have hsplit : sumAR F n (e.symm (a, s)) aux (x k) j = xor (F a (aux i0) (x k) j) (c s k j) := by
        simp only [sumAR]
        rw [bigXor_split _ i0]
        congr 1
        · simp [e, Equiv.funSplitAt_symm_apply]
        · simp only [c]
          congr 1
          funext i
          by_cases h : i = i0
          · subst h; simp
          · simp [h, e, Equiv.funSplitAt_symm_apply]
      rw [hsplit]
      cases F a (aux i0) (x k) j <;> cases c s k j <;> cases y k j <;> simp
    have hw := hunif (aux i0) hi0
    have hRc : (Fintype.card R : ℝ) ≠ 0 := by
      intro h0
      have := hw y
      unfold uprob at this
      rw [h0, div_zero] at this
      have : (0 : ℝ) < 1 / ((2 : ℝ) ^ b) ^ q' := by positivity
      linarith
    have htotal : (Finset.univ.filter
        (fun r : Fin n → R => ∀ k, sumAR F n r aux (x k) = y k)).card =
        ∑ s : {j // j ≠ i0} → R, (Finset.univ.filter
          (fun a : R => ∀ k, F a (aux i0) (x k) = fun j => xor (y k j) (c s k j))).card := by
      rw [Finset.card_filter, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun a _ => if_congr (key a s) rfl rfl
    have hcard : (Fintype.card (Fin n → R) : ℝ) =
        Fintype.card ({j // j ≠ i0} → R) * Fintype.card R := by
      rw [Fintype.card_congr e, Fintype.card_prod]; push_cast; ring
    have hc0 : (Fintype.card (Fin n → R) : ℝ) ≠ 0 := by
      rw [hcard]
      refine mul_ne_zero ?_ hRc
      have : 0 < Fintype.card ({j // j ≠ i0} → R) := by
        have : Nonempty R := Fintype.card_pos_iff.mp (by
          rcases Nat.eq_zero_or_pos (Fintype.card R) with h | h
          · exact absurd (by exact_mod_cast h) hRc
          · exact h)
        exact Fintype.card_pos
      exact_mod_cast this.ne'
    have hu := card_filter_eq (fun r : Fin n → R => ∀ k, sumAR F n r aux (x k) = y k)
    rw [htotal] at hu
    push_cast at hu
    simp only [card_filter_eq, hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
    rw [hcard] at hu hc0
    have := mul_right_cancel₀ hc0 (hu.symm.trans (by ring) :
      uprob (fun r : Fin n → R => ∀ k, sumAR F n r aux (x k) = y k) *
        (↑(Fintype.card ({ j // j ≠ i0 } → R)) * ↑(Fintype.card R)) =
        1 / ((2 : ℝ) ^ b) ^ q' * (↑(Fintype.card ({ j // j ≠ i0 } → R)) * ↑(Fintype.card R)))
    exact this
