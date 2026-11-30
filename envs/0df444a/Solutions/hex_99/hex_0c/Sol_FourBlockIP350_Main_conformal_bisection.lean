-- Prove2me | solution 1 for FourBlockIP350.Main.conformal_bisection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:01:18.18838+00:00
-- url     : https://prove2.me/submissions/d9524c17-5adf-47fb-84ac-ce6337bd7a78

import Mathlib
import Definitions.hex_e7.hex_1c.Def_FourBlockIP350_Main_Decomposition
import Definitions.hex_21.hex_b7.Def_FourBlockIP350_Main_Penalty

namespace FourBlockIP350.Main.PEN2

open FourBlockIP350.Main
open scoped BigOperators

/-- sign of a coordinate -/
def sgn {V : Type} (δ : V → ℤ) (j : V) : ℤ := if δ j < 0 then -1 else 1

lemma sgn_sq {V : Type} (δ : V → ℤ) (j : V) : sgn δ j * sgn δ j = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_mul_self {V : Type} (δ : V → ℤ) (j : V) : sgn δ j * δ j = |δ j| := by
  unfold sgn; split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

lemma abs_sgn {V : Type} (δ : V → ℤ) (j : V) : |sgn δ j| = 1 := by
  unfold sgn; split_ifs <;> norm_num

/-- the sign-flipped n-fold -/
def flip {k n : ℕ} (Q : NFold k n) (δ : LocalCol k n → ℤ) : NFold k n :=
  ⟨fun i a b => sgn δ (i, b) * Q.B i a b, fun i a b => sgn δ (i, b) * Q.D i a b⟩

lemma flip_matrix {k n : ℕ} (Q : NFold k n) (δ : LocalCol k n → ℤ) (r : BlockRow k n)
    (j : LocalCol k n) : (flip Q δ).matrix r j = sgn δ j * Q.matrix r j := by
  obtain ⟨o, a⟩ := r
  obtain ⟨i, b⟩ := j
  cases o with
  | none => simp [NFold.matrix, flip]
  | some i' =>
    simp only [NFold.matrix, flip]
    split_ifs with h
    · subst h; rfl
    · simp

lemma flip_bounded {k n Δ : ℕ} (Q : NFold k n) (hQ : Q.Bounded Δ) (δ : LocalCol k n → ℤ) :
    (flip Q δ).Bounded Δ := by
  intro i a b
  simp only [flip, abs_mul, abs_sgn, one_mul]
  exact hQ i a b

theorem conformal_bisection' {k n Δ N : ℕ} (hN : 0 < N) (hdil : UniformDilation k Δ N)
    (hn : 0 < n)
    (Q : NFold k n) (hQ : Q.Bounded Δ)
    (δ : LocalCol k n → ℤ) (w : BlockRow k n → ℤ)
    (heq : Q.matrix.mulVec δ = (2 * (N : ℤ)) • w) :
    ∃ δ' δ'' : LocalCol k n → ℤ,
      δ = δ' + δ'' ∧ Conformal δ' δ ∧ Conformal δ'' δ ∧
      Q.matrix.mulVec δ' = (N : ℤ) • w ∧ Q.matrix.mulVec δ'' = (N : ℤ) • w := by
  classical
  set Q' := flip Q δ with hQ'
  have hidp := hdil n hn Q' (flip_bounded Q hQ δ) w
  set z : LocalCol k n → ℤ := fun j => |δ j| with hz
  have hmul' : ∀ r, ∑ j, Q'.matrix r j * z j = 2 * (N : ℤ) * w r := by
    intro r
    have h1 := congrFun heq r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hQ', flip_matrix, hz]
    dsimp only
    rw [← sgn_mul_self]
    linear_combination (Q.matrix r j * δ j) * sgn_sq δ j
  have hmem : (fun j => (z j : ℝ) / 2) ∈ DilationPolyhedron Q' N w := by
    refine ⟨fun j => ?_, fun r => ?_⟩
    · show (0:ℝ) ≤ ((|δ j| : ℤ) : ℝ) / 2
      positivity
    · have := hmul' r
      have h2 : (∑ j, (Q'.matrix r j : ℝ) * ((z j : ℝ) / 2)) =
          ((∑ j, Q'.matrix r j * z j : ℤ) : ℝ) / 2 := by
        push_cast; rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [h2, this]; push_cast; ring
  have hzx : (fun j => (z j : ℝ)) = ((2:ℕ) : ℝ) • (fun j => (z j : ℝ) / 2) := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  obtain ⟨v, hvP, hvsum⟩ := hidp 2 (by norm_num) z ⟨_, hmem, hzx⟩
  -- integer facts about v
  have hvnn : ∀ i j, 0 ≤ v i j := by
    intro i j
    have : (0:ℝ) ≤ (v i j : ℝ) := (hvP i).1 j
    exact_mod_cast this
  have hveq : ∀ i r, ∑ j, Q'.matrix r j * v i j = (N : ℤ) * w r := by
    intro i r
    have : ∑ j, (Q'.matrix r j : ℝ) * (v i j : ℝ) = (N : ℝ) * (w r : ℝ) := (hvP i).2 r
    exact_mod_cast this
  have hv01 : ∀ j, v 0 j + v 1 j = z j := by
    intro j
    have := congrFun hvsum j
    simpa [Fin.sum_univ_two] using this
  refine ⟨fun j => sgn δ j * v 0 j, fun j => sgn δ j * v 1 j, ?_, ?_, ?_, ?_, ?_⟩
  · funext j
    simp only [Pi.add_apply]
    rw [← mul_add, hv01, hz]
    dsimp only
    rw [← sgn_mul_self, ← mul_assoc, sgn_sq, one_mul]
  · intro j
    have h0 := hvnn 0 j; have h1 := hvnn 1 j; have hs := hv01 j
    simp only [hz] at hs
    refine ⟨?_, ?_⟩
    · have : sgn δ j * v 0 j * δ j = v 0 j * |δ j| := by
        rw [← sgn_mul_self]
        ring
      rw [this]; positivity
    · rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]; linarith
  · intro j
    have h0 := hvnn 0 j; have h1 := hvnn 1 j; have hs := hv01 j
    simp only [hz] at hs
    refine ⟨?_, ?_⟩
    · have : sgn δ j * v 1 j * δ j = v 1 j * |δ j| := by
        rw [← sgn_mul_self]
        ring
      rw [this]; positivity
    · rw [abs_mul, abs_sgn, one_mul, abs_of_nonneg h1]; linarith
  · funext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← hveq 0 r]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hQ', flip_matrix]; ring
  · funext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [← hveq 1 r]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hQ', flip_matrix]; ring

end FourBlockIP350.Main.PEN2

open FourBlockIP350.Main

theorem solution {k n Δ N : ℕ} (hk : 0 < k) (hn : 0 < n)
    (hΔ : 0 < Δ) (hN : 0 < N) (hdil : UniformDilation k Δ N)
    (Q : NFold k n) (hQ : Q.Bounded Δ)
    (δ : LocalCol k n → ℤ) (w : BlockRow k n → ℤ)
    (heq : Q.matrix.mulVec δ = (2 * (N : ℤ)) • w) :
    ∃ δ' δ'' : LocalCol k n → ℤ,
      δ = δ' + δ'' ∧ Conformal δ' δ ∧ Conformal δ'' δ ∧
      Q.matrix.mulVec δ' = (N : ℤ) • w ∧ Q.matrix.mulVec δ'' = (N : ℤ) • w :=
  FourBlockIP350.Main.PEN2.conformal_bisection' hN hdil hn Q hQ δ w heq
