-- Prove2me | solution 1 for GoodViewsNotEnough.complete_scene_gram_matrix
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T16:39:04.135643+00:00
-- url     : https://prove2.me/submissions/9e5cb3da-6287-48f3-9219-678b28253baf

import Mathlib
import Definitions.hex_ae.hex_66.Def_GoodViewsNotEnough_Basic

open MeasureTheory Complex

namespace GoodViewsNotEnough

theorem _root_.solution (r : Fin 513 → Fin 512 → ℝ) (hr : IsCenteredOrthonormalBasis r) :
    (∀ h : Fin 513 → (Fin 512 → Bool) → Fin 512 → ℝ, (∀ s U U', h s U = h s U') → IsWhitenedHD h →
      ∃ Q ∈ Matrix.orthogonalGroup (Fin 512) ℝ, ∀ s U, h s U = Q.mulVec (r s)) ∧
    (∀ s s', ∑ a, r s a * r s' a = (if s = s' then 1 / hdSceneProb s else 0) - 1) ∧
    (∀ s : Fin 513, (s : ℕ) < 2 → ∑ a, r s a ^ 2 = 3) ∧
    (∀ s : Fin 513, 2 ≤ (s : ℕ) → ∑ a, r s a ^ 2 = 1021) ∧
    (∀ s s' : Fin 513, s ≠ s' → (s : ℕ) < 2 → (s' : ℕ) < 2 → ∑ a, (r s a - r s' a) ^ 2 = 8) ∧
    (∀ s s' : Fin 513, (s : ℕ) < 2 → 2 ≤ (s' : ℕ) → ∑ a, (r s a - r s' a) ^ 2 = 1026) ∧
    (∀ s s' : Fin 513, s ≠ s' → 2 ≤ (s : ℕ) → 2 ≤ (s' : ℕ) → ∑ a, (r s a - r s' a) ^ 2 = 2044) := by
  classical
  have mass : ∑ s, hdSceneProb s = 1 := by
    have eqn (s : Fin 513) : hdSceneProb s = (1/1022 : ℝ) +
        (if s = 0 then 1/4-1/1022 else 0) + (if s = 1 then 1/4-1/1022 else 0) := by
      unfold hdSceneProb
      split_ifs <;> first | (exfalso; omega) | norm_num
    simp [eqn, Finset.sum_add_distrib] <;> norm_num
  let A : Matrix (Fin 513) (Fin 513) ℝ := fun s => Fin.cons 1 (r s)
  let B : Matrix (Fin 513) (Fin 513) ℝ := fun i s => hdSceneProb s * A s i
  have hBA : B * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simpa [A,B] using mass
    · simpa [A,B, Ne.symm (Fin.succ_ne_zero b)] using hr.1 _
    · simpa [A,B] using hr.1 _
    · simpa [A,B] using hr.2 _ _
  have hAB : A * B = 1 := (Matrix.mul_eq_one_comm_of_equiv (A := B) (B := A) (Equiv.refl _)).mp hBA
  have gram (s t : Fin 513) : ∑ a, r s a * r t a = (if s = t then 1 / hdSceneProb s else 0) - 1 := by
    have eqn := congrArg (fun C : Matrix (Fin 513) (Fin 513) ℝ => C s t) hAB
    change (A * B) s t = (1 : Matrix (Fin 513) (Fin 513) ℝ) s t at eqn
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at eqn
    simp only [A,B,Fin.cons_zero,
      Fin.cons_succ, mul_one, one_mul] at eqn
    simp_rw [show ∀ a, r s a * (hdSceneProb t * r t a) = hdSceneProb t * (r s a * r t a) by
      intro; ring, ← Finset.mul_sum] at eqn
    have hp : 0 < hdSceneProb t := by unfold hdSceneProb; split <;> norm_num
    by_cases e : s = t
    · subst s
      simp at eqn ⊢
      field_simp [hp.ne'] <;> simp only [pow_two] <;> nlinarith
    · simp [e] at eqn ⊢
      have hz : hdSceneProb t * (1 + ∑ a, r s a * r t a) = 0 := by linarith
      have := (mul_eq_zero.mp hz).resolve_left hp.ne'
      linarith
  refine ⟨?_, gram, ?_, ?_, ?_, ?_, ?_⟩
  · intro h hind hw
    let y := fun s => h s (fun _ => false)
    have collapse (f : Fin 513 → ℝ) : popMean (fun s _ => f s) = ∑ s, hdSceneProb s * f s := by
      unfold popMean
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have card : Fintype.card (Fin 512 → Bool) = 2^512 := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [card, Nat.cast_pow, Nat.cast_ofNat]
      unfold cubeProb
      field_simp
    have hy (s U) : h s U = y s := hind s U _
    have yc (a) : ∑ s, hdSceneProb s * y s a = 0 := by
      simpa only [hy, collapse] using hw.1 a
    have yo (a b) : ∑ s, hdSceneProb s * (y s a * y s b) = if a = b then 1 else 0 := by
      simpa only [hy, collapse] using hw.2 a b
    let Q : Matrix (Fin 512) (Fin 512) ℝ := fun a b => ∑ s, hdSceneProb s * y s a * r s b
    have recon (s a) : Q.mulVec (r s) a = y s a := by
      simp only [Matrix.mulVec, dotProduct, Q, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, gram]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_one, yc, sub_zero, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hp : hdSceneProb s ≠ 0 := by unfold hdSceneProb; split <;> norm_num
      field_simp
    refine ⟨Q, (Matrix.mem_orthogonalGroup_iff (Fin 512) ℝ).mpr ?_, fun s U => by ext a; rw [hy, recon]⟩
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    have expand (k : Fin 512) : Q a k * Q b k =
        ∑ s, hdSceneProb s * y s a * r s k * Q b k := Finset.sum_mul Finset.univ (fun s => hdSceneProb s * y s a * r s k) (Q b k)
    rw [Finset.sum_congr rfl (fun k _ => expand k), Finset.sum_comm]
    rw [← yo a b]
    apply Finset.sum_congr rfl
    intro s _
    rw [← recon s b]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · intro s hs
    have hh := gram s s
    norm_num [pow_two, hdSceneProb, hs] at hh ⊢
    exact hh
  · intro s hs
    have hn := not_lt.mpr hs
    have hh := gram s s
    norm_num [pow_two, hdSceneProb, hn] at hh ⊢
    exact hh
  all_goals
    intro s t
    intros
    have e : s ≠ t := by first | assumption | intro he; subst t; omega
    have d : ∑ a, (r s a - r t a)^2 =
        (∑ a, r s a*r s a) + (∑ a, r t a*r t a) - 2*(∑ a, r s a*r t a) := by
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    rw [d, gram, gram, gram]
    simp_all [hdSceneProb]
    all_goals first | norm_num <;> done | split_ifs <;> first | (exfalso; omega) | norm_num

end GoodViewsNotEnough
