-- Prove2me | solution 1 for AirrW2PICodeN19.pi_code_t1_min_blocklength_7
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T09:05:57.348201+00:00
-- url     : https://prove2.me/submissions/a73d0f85-8d8a-4d03-a204-10d2e52d1266

import Mathlib
import Definitions.hex_38.hex_c3.Def_AirrW2PICodeN19
set_option autoImplicit false
open Finset
open AirrW2PICodeN19

namespace AirrW2PICodeN19


theorem comm_ZP (n : ℕ) (y : Fin (n + 1) → ℂ) :
    spinZ n (spinPlus n y) = spinPlus n (spinZ n y) + spinPlus n y := by
  funext k
  simp only [spinZ, spinPlus, Pi.add_apply]
  split_ifs with h
  · push_cast; ring
  · simp

theorem comm_MZ (n : ℕ) (y : Fin (n + 1) → ℂ) :
    spinMinus n (spinZ n y) = spinZ n (spinMinus n y) + spinMinus n y := by
  funext k
  simp only [spinZ, spinMinus, Pi.add_apply]
  split_ifs with h
  · have : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    simp only [this]; push_cast; ring
  · simp

theorem sqc (r : ℝ) (h : 0 ≤ r) : ((Real.sqrt r : ℝ) : ℂ) * ((Real.sqrt r : ℝ) : ℂ) = (r : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt h]

theorem comm_MP (n : ℕ) (y : Fin (n + 1) → ℂ) :
    spinMinus n (spinPlus n y) = spinPlus n (spinMinus n y) - 2 • spinZ n y := by
  funext ⟨a, ha⟩
  simp only [spinZ, spinMinus, spinPlus, Pi.sub_apply, Pi.smul_apply]
  rcases a with _ | b
  · by_cases h1 : 1 < n + 1
    · simp [h1]
      have h := sqc (n : ℝ) (Nat.cast_nonneg _)
      push_cast at h
      linear_combination (-(y 0)) * h
    · have : n = 0 := by omega
      subst this
      simp
  · by_cases h1 : b + 1 + 1 < n + 1
    · simp [h1]
      rw [dif_pos (by omega)]
      have h1 : ((Real.sqrt ((b:ℝ) + 1) : ℝ) : ℂ) * ((Real.sqrt ((b:ℝ) + 1) : ℝ) : ℂ) = (b:ℂ) + 1 := by
        rw [sqc _ (by positivity)]; push_cast; ring
      have h3 : ((Real.sqrt ((b:ℝ) + 1 + 1) : ℝ) : ℂ) * ((Real.sqrt ((b:ℝ) + 1 + 1) : ℝ) : ℂ) = (b:ℂ) + 1 + 1 := by
        rw [sqc _ (by positivity)]; push_cast; ring
      have h2 : ((Real.sqrt (((n - b : ℕ)) : ℝ) : ℝ) : ℂ) * ((Real.sqrt (((n - b : ℕ)) : ℝ) : ℝ) : ℂ) = (n:ℂ) - b := by
        rw [sqc _ (Nat.cast_nonneg _), Nat.cast_sub (by omega)]; push_cast; ring
      have h4 : ((Real.sqrt (((n - (b + 1) : ℕ)) : ℝ) : ℝ) : ℂ) * ((Real.sqrt (((n - (b + 1) : ℕ)) : ℝ) : ℝ) : ℂ) = (n:ℂ) - (b + 1) := by
        rw [sqc _ (Nat.cast_nonneg _), Nat.cast_sub (by omega)]; push_cast; ring
      have key : ∀ s1 t s2 t2 Y : ℂ, s1*s1 = (b:ℂ)+1 → t*t = (n:ℂ)-b → s2*s2 = (b:ℂ)+1+1 →
          t2*t2 = (n:ℂ)-(b+1) → s1*t*(s1*t*Y) = s2*t2*(s2*t2*Y) - 2*((n:ℂ)/2-((b:ℂ)+1))*Y := by
        intro s1 t s2 t2 Y e1 e2 e3 e4
        linear_combination Y*(t^2*e1 + ((b:ℂ)+1)*e2 - t2^2*e3 - ((b:ℂ)+1+1)*e4)
      have := key _ _ _ _ (y ⟨b + 1, ha⟩) h1 h2 h3 h4
      linear_combination this
    · have : n = b + 1 := by omega
      subst this
      simp
      have h1 := sqc ((b:ℝ) + 1) (by positivity)
      push_cast at h1
      linear_combination (y ⟨b + 1, ha⟩) * h1



theorem adj_PM (n : ℕ) (x y : Fin (n + 1) → ℂ) :
    dickeInner (spinPlus n x) y = dickeInner x (spinMinus n y) := by
  unfold dickeInner
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (f := fun k : Fin (n+1) => (starRingEnd ℂ) (x k) * spinMinus n y k)]
  simp [spinPlus, spinMinus]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : (⟨i.val+1, by omega⟩ : Fin (n+1)) = i.succ := rfl
  have e2 : (⟨i.val, by omega⟩ : Fin (n+1)) = i.castSucc := rfl
  simp only [e1, e2]
  ring

theorem adj_Z (n : ℕ) (x y : Fin (n + 1) → ℂ) :
    dickeInner (spinZ n x) y = dickeInner x (spinZ n y) := by
  unfold dickeInner spinZ
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem di_comm (n : ℕ) (x y : Fin (n + 1) → ℂ) :
    dickeInner x y = starRingEnd ℂ (dickeInner y x) := by
  unfold dickeInner
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_comm]

theorem adj_MP (n : ℕ) (x y : Fin (n + 1) → ℂ) :
    dickeInner (spinMinus n x) y = dickeInner x (spinPlus n y) := by
  rw [di_comm n (spinMinus n x) y, ← adj_PM, ← di_comm]

theorem di_add_right (n : ℕ) (x y z : Fin (n + 1) → ℂ) :
    dickeInner x (y + z) = dickeInner x y + dickeInner x z := by
  simp [dickeInner, mul_add, Finset.sum_add_distrib]

theorem di_add_left (n : ℕ) (x y z : Fin (n + 1) → ℂ) :
    dickeInner (x + y) z = dickeInner x z + dickeInner y z := by
  simp [dickeInner, add_mul, Finset.sum_add_distrib]

theorem di_smul_right (n : ℕ) (c : ℂ) (x y : Fin (n + 1) → ℂ) :
    dickeInner x (c • y) = c * dickeInner x y := by
  simp [dickeInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem di_smul_left (n : ℕ) (c : ℂ) (x y : Fin (n + 1) → ℂ) :
    dickeInner (c • x) y = starRingEnd ℂ c * dickeInner x y := by
  simp [dickeInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem di_sub_right (n : ℕ) (x y z : Fin (n + 1) → ℂ) :
    dickeInner x (y - z) = dickeInner x y - dickeInner x z := by
  simp [dickeInner, mul_sub, Finset.sum_sub_distrib]

theorem di_self_zero (n : ℕ) (x : Fin (n + 1) → ℂ) (h : dickeInner x x = 0) : x = 0 := by
  have h1 : ∑ k : Fin (n + 1), ((Complex.normSq (x k) : ℝ) : ℂ) = 0 := by
    rw [← h]; unfold dickeInner
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
  have h2 : ∑ k : Fin (n + 1), Complex.normSq (x k) = 0 := by
    exact_mod_cast h1
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (x k))).1 h2
  funext k
  have := h3 k (Finset.mem_univ k)
  simpa using this

noncomputable def opS (n : ℕ) (a0 a1 a2 a3 : ℂ) (w : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  a0 • w + a1 • spinZ n w + a2 • spinPlus n w + a3 • spinMinus n w

noncomputable def EE (n : ℕ) (x y : Fin (n + 1) → ℂ) (p q r : ℕ) : ℂ :=
  dickeInner x (spinMonomial n p q r y)

theorem gram_exp (n : ℕ) (x y : Fin (n + 1) → ℂ) (a0 a1 a2 a3 b0 b1 b2 b3 : ℂ) :
    dickeInner (opS n a0 a1 a2 a3 x) (opS n b0 b1 b2 b3 y) =
      (starRingEnd ℂ a0) * (b0 * EE n x y 0 0 0 + b1 * EE n x y 0 1 0 + b2 * EE n x y 1 0 0 + b3 * EE n x y 0 0 1)
    + (starRingEnd ℂ a1) * (b0 * EE n x y 0 1 0 + b1 * EE n x y 0 2 0 + b2 * (EE n x y 1 1 0 + EE n x y 1 0 0) + b3 * EE n x y 0 1 1)
    + (starRingEnd ℂ a2) * (b0 * EE n x y 0 0 1 + b1 * (EE n x y 0 1 1 + EE n x y 0 0 1) + b2 * (EE n x y 1 0 1 - 2 * EE n x y 0 1 0) + b3 * EE n x y 0 0 2)
    + (starRingEnd ℂ a3) * (b0 * EE n x y 1 0 0 + b1 * EE n x y 1 1 0 + b2 * EE n x y 2 0 0 + b3 * EE n x y 1 0 1) := by
  have hZ : ∀ w : Fin (n+1) → ℂ, spinMonomial n 0 1 0 w = spinZ n w := fun w => rfl
  have hP : ∀ w : Fin (n+1) → ℂ, spinMonomial n 1 0 0 w = spinPlus n w := fun w => rfl
  have hM : ∀ w : Fin (n+1) → ℂ, spinMonomial n 0 0 1 w = spinMinus n w := fun w => rfl
  have h0 : ∀ w : Fin (n+1) → ℂ, spinMonomial n 0 0 0 w = w := fun w => rfl
  have hZZ : ∀ w : Fin (n+1) → ℂ, spinMonomial n 0 2 0 w = spinZ n (spinZ n w) := fun w => rfl
  have hPZ : ∀ w : Fin (n+1) → ℂ, spinMonomial n 1 1 0 w = spinPlus n (spinZ n w) := fun w => rfl
  have hZM : ∀ w : Fin (n+1) → ℂ, spinMonomial n 0 1 1 w = spinZ n (spinMinus n w) := fun w => rfl
  have hPM : ∀ w : Fin (n+1) → ℂ, spinMonomial n 1 0 1 w = spinPlus n (spinMinus n w) := fun w => rfl
  have hMM : ∀ w : Fin (n+1) → ℂ, spinMonomial n 0 0 2 w = spinMinus n (spinMinus n w) := fun w => rfl
  have hPP : ∀ w : Fin (n+1) → ℂ, spinMonomial n 2 0 0 w = spinPlus n (spinPlus n w) := fun w => rfl
  unfold opS
  have q00 : dickeInner x y = EE n x y 0 0 0 := by unfold EE; rw [h0]
  have q01 : dickeInner x (spinZ n y) = EE n x y 0 1 0 := by unfold EE; rw [hZ]
  have q02 : dickeInner x (spinPlus n y) = EE n x y 1 0 0 := by unfold EE; rw [hP]
  have q03 : dickeInner x (spinMinus n y) = EE n x y 0 0 1 := by unfold EE; rw [hM]
  have q10 : dickeInner (spinZ n x) y = EE n x y 0 1 0 := by rw [adj_Z]; exact q01
  have q11 : dickeInner (spinZ n x) (spinZ n y) = EE n x y 0 2 0 := by unfold EE; rw [adj_Z, hZZ]
  have q12 : dickeInner (spinZ n x) (spinPlus n y) = EE n x y 1 1 0 + EE n x y 1 0 0 := by
    unfold EE; rw [adj_Z, comm_ZP, di_add_right, hPZ, hP]
  have q13 : dickeInner (spinZ n x) (spinMinus n y) = EE n x y 0 1 1 := by unfold EE; rw [adj_Z, hZM]
  have q20 : dickeInner (spinPlus n x) y = EE n x y 0 0 1 := by rw [adj_PM]; exact q03
  have q21 : dickeInner (spinPlus n x) (spinZ n y) = EE n x y 0 1 1 + EE n x y 0 0 1 := by
    unfold EE; rw [adj_PM, comm_MZ, di_add_right, hZM, hM]
  have q22 : dickeInner (spinPlus n x) (spinPlus n y) = EE n x y 1 0 1 - 2 * EE n x y 0 1 0 := by
    unfold EE; rw [adj_PM, comm_MP, two_smul, di_sub_right, di_add_right, hPM, hZ]; ring
  have q23 : dickeInner (spinPlus n x) (spinMinus n y) = EE n x y 0 0 2 := by unfold EE; rw [adj_PM, hMM]
  have q30 : dickeInner (spinMinus n x) y = EE n x y 1 0 0 := by rw [adj_MP]; exact q02
  have q31 : dickeInner (spinMinus n x) (spinZ n y) = EE n x y 1 1 0 := by unfold EE; rw [adj_MP, hPZ]
  have q32 : dickeInner (spinMinus n x) (spinPlus n y) = EE n x y 2 0 0 := by unfold EE; rw [adj_MP, hPP]
  have q33 : dickeInner (spinMinus n x) (spinMinus n y) = EE n x y 1 0 1 := by unfold EE; rw [adj_MP, hPM]
  simp only [di_add_left, di_add_right, di_smul_left, di_smul_right, q00, q01, q02, q03, q10, q11, q12, q13,
    q20, q21, q22, q23, q30, q31, q32, q33]
  ring

theorem opS_row (n : ℕ) (a0 a1 a2 a3 : ℂ) (w : Fin (n + 1) → ℂ) (k : Fin (n + 1)) :
    opS n a0 a1 a2 a3 w k = (a0 + a1 * (((n : ℝ) / 2 - (k.val : ℝ) : ℝ) : ℂ)) * w k
      + a2 * spinPlus n w k + a3 * spinMinus n w k := by
  simp only [opS, spinZ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem opS_lin (n : ℕ) (a0 a1 a2 a3 c d : ℂ) (x y : Fin (n + 1) → ℂ) :
    opS n a0 a1 a2 a3 (c • x - d • y) = c • opS n a0 a1 a2 a3 x - d • opS n a0 a1 a2 a3 y := by
  funext k
  simp only [opS_row, spinPlus, spinMinus, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem sqrt_ne (m : ℕ) (h : 0 < m) : ((Real.sqrt (m : ℝ) : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.2 (by exact_mod_cast h)).ne'

theorem det_up (n : ℕ) (a0 a1 a2 a3 : ℂ) (h2 : a2 ≠ 0) (w : Fin (n + 1) → ℂ)
    (hw : opS n a0 a1 a2 a3 w = 0) (h0 : w ⟨0, by omega⟩ = 0) : w = 0 := by
  have key : ∀ a : ℕ, ∀ ha : a < n + 1, w ⟨a, ha⟩ = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      rcases a with _ | b
      · exact h0
      · have hb : b < n + 1 := by omega
        have hwb : w ⟨b, hb⟩ = 0 := ih b (by omega) hb
        have hrow := congrFun hw ⟨b, hb⟩
        rw [opS_row] at hrow
        have hM : spinMinus n w ⟨b, hb⟩ = 0 := by
          simp only [spinMinus]
          split_ifs with h
          · rw [ih (b - 1) (by omega) (by omega)]; simp
          · rfl
        have hP : spinPlus n w ⟨b, hb⟩ = ((Real.sqrt (((b + 1) * (n - b) : ℕ) : ℝ) : ℝ) : ℂ) * w ⟨b + 1, ha⟩ := by
          simp only [spinPlus]
          rw [dif_pos (by omega)]
        rw [hM, hP, hwb] at hrow
        simp only [Pi.zero_apply, mul_zero, zero_add, add_zero] at hrow
        have hne := sqrt_ne ((b + 1) * (n - b)) (Nat.mul_pos (by omega) (by omega))
        rcases mul_eq_zero.1 hrow with h | h
        · exact absurd h h2
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hne
          · exact h
  funext k
  exact key k.val k.isLt

theorem det_down (n : ℕ) (a0 a1 a2 a3 : ℂ) (h2 : a2 = 0) (h3 : a3 ≠ 0) (w : Fin (n + 1) → ℂ)
    (hw : opS n a0 a1 a2 a3 w = 0) (h0 : w ⟨n, by omega⟩ = 0) : w = 0 := by
  have key : ∀ j : ℕ, ∀ a : ℕ, ∀ ha : a < n + 1, a + j = n → w ⟨a, ha⟩ = 0 := by
    intro j
    induction j with
    | zero => intro a ha h; have : a = n := by omega
              subst this; exact h0
    | succ j ih =>
      intro a ha h
      have hb : a + 1 < n + 1 := by omega
      have hwb : w ⟨a + 1, hb⟩ = 0 := ih (a + 1) hb (by omega)
      have hrow := congrFun hw ⟨a + 1, hb⟩
      rw [opS_row] at hrow
      have hM : spinMinus n w ⟨a + 1, hb⟩ = ((Real.sqrt (((a + 1) * (n + 1 - (a + 1)) : ℕ) : ℝ) : ℝ) : ℂ) * w ⟨a, ha⟩ := by
        simp only [spinMinus]
        rw [dif_pos (by omega)]
        rfl
      rw [hM, hwb, h2] at hrow
      simp only [Pi.zero_apply, mul_zero, zero_add, add_zero, zero_mul] at hrow
      have hne := sqrt_ne ((a + 1) * (n + 1 - (a + 1))) (Nat.mul_pos (by omega) (by omega))
      rcases mul_eq_zero.1 hrow with h | h
      · exact absurd h h3
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hne
        · exact h
  funext k
  exact key (n - k.val) k.val k.isLt (by have := k.isLt; omega)

theorem det_diag (n : ℕ) (a0 a1 a2 a3 : ℂ) (h2 : a2 = 0) (h3 : a3 = 0) (hne : ¬ (a0 = 0 ∧ a1 = 0))
    : ∃ k0 : Fin (n + 1), ∀ w : Fin (n + 1) → ℂ, opS n a0 a1 a2 a3 w = 0 → w k0 = 0 → w = 0 := by
  have hrow : ∀ (w : Fin (n + 1) → ℂ), opS n a0 a1 a2 a3 w = 0 → ∀ k : Fin (n + 1),
      (a0 + a1 * (((n : ℝ) / 2 - (k.val : ℝ) : ℝ) : ℂ)) * w k = 0 := by
    intro w hw k
    have := congrFun hw k
    rw [opS_row, h2, h3] at this
    simpa using this
  by_cases hex : ∃ k : Fin (n + 1), a0 + a1 * (((n : ℝ) / 2 - (k.val : ℝ) : ℝ) : ℂ) = 0
  · obtain ⟨k0, hk0⟩ := hex
    refine ⟨k0, fun w hw hk => ?_⟩
    funext k
    by_cases hk' : k = k0
    · subst hk'; exact hk
    · have := hrow w hw k
      rcases mul_eq_zero.1 this with h | h
      · exfalso
        have h1 : a1 ≠ 0 := by
          intro h1
          apply hne
          rw [h1] at hk0
          simp at hk0
          exact ⟨hk0, h1⟩
        have : a1 * ((((k0.val : ℝ) - (k.val : ℝ)) : ℝ) : ℂ) = 0 := by
          push_cast at h hk0 ⊢; linear_combination h - hk0
        rcases mul_eq_zero.1 this with h' | h'
        · exact h1 h'
        · have : (k0.val : ℝ) = k.val := by
            have := Complex.ofReal_eq_zero.1 h'; linarith
          exact hk' (Fin.ext (by exact_mod_cast this.symm))
      · simpa using h
  · refine ⟨⟨0, by omega⟩, fun w hw _ => ?_⟩
    funext k
    have := hrow w hw k
    rcases mul_eq_zero.1 this with h | h
    · exact absurd ⟨k, h⟩ hex
    · simpa using h

theorem det_all (n : ℕ) (a0 a1 a2 a3 : ℂ) (hne : ¬ (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0)) :
    ∃ k0 : Fin (n + 1), ∀ w : Fin (n + 1) → ℂ, opS n a0 a1 a2 a3 w = 0 → w k0 = 0 → w = 0 := by
  by_cases h2 : a2 = 0
  · by_cases h3 : a3 = 0
    · exact det_diag n a0 a1 a2 a3 h2 h3 (fun h => hne ⟨h.1, h.2, h2, h3⟩)
    · exact ⟨⟨n, by omega⟩, fun w hw h0 => det_down n a0 a1 a2 a3 h2 h3 w hw h0⟩
  · exact ⟨⟨0, by omega⟩, fun w hw h0 => det_up n a0 a1 a2 a3 h2 w hw h0⟩

theorem ker_lemma (n : ℕ) (a0 a1 a2 a3 : ℂ) (u v : Fin (n + 1) → ℂ)
    (hu : dickeInner u u = 1) (hv : dickeInner v v = 1) (huv : dickeInner u v = 0)
    (h1 : opS n a0 a1 a2 a3 u = 0) (h2 : opS n a0 a1 a2 a3 v = 0) :
    a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 := by
  by_contra hne
  obtain ⟨k0, hk0⟩ := det_all n a0 a1 a2 a3 hne
  have hw : opS n a0 a1 a2 a3 (u k0 • v - v k0 • u) = 0 := by
    rw [opS_lin, h1, h2]; simp
  have hwk : (u k0 • v - v k0 • u) k0 = 0 := by simp; ring
  have hw0 := hk0 _ hw hwk
  have hvu : dickeInner v u = 0 := by rw [di_comm, huv]; simp
  have e1 : v k0 = 0 := by
    have := congrArg (dickeInner u) hw0
    rw [di_sub_right, di_smul_right, di_smul_right, huv, hu] at this
    simpa [dickeInner] using this
  have e2 : u k0 = 0 := by
    have := congrArg (dickeInner v) hw0
    rw [di_sub_right, di_smul_right, di_smul_right, hvu, hv] at this
    simpa [dickeInner] using this
  have := hk0 u h1 e2
  rw [this] at hu
  simp [dickeInner] at hu

theorem main (n : ℕ) (hn : n < 7) : ¬ ∃ u v : Fin (n + 1) → ℂ, IsPICode n 1 u v := by
  rintro ⟨u, v, hu, hv, huv, hc⟩
  have hvu : dickeInner v u = 0 := by rw [di_comm, huv]; simp
  have ev : ∀ p q r : ℕ, p + q + r ≤ 2 → EE n u u p q r = EE n v v p q r := fun p q r h =>
    (hc p q r (by omega)).1
  have ec : ∀ p q r : ℕ, p + q + r ≤ 2 → EE n u v p q r = 0 := fun p q r h =>
    (hc p q r (by omega)).2
  have hcross : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : ℂ,
      dickeInner (opS n a0 a1 a2 a3 u) (opS n b0 b1 b2 b3 v) = 0 := by
    intro a0 a1 a2 a3 b0 b1 b2 b3
    rw [gram_exp]
    simp only [ec 0 0 0 (by norm_num), ec 0 1 0 (by norm_num), ec 1 0 0 (by norm_num),
      ec 0 0 1 (by norm_num), ec 0 2 0 (by norm_num), ec 1 1 0 (by norm_num), ec 0 1 1 (by norm_num),
      ec 1 0 1 (by norm_num), ec 0 0 2 (by norm_num), ec 2 0 0 (by norm_num)]
    ring
  have hdiag : ∀ a0 a1 a2 a3 : ℂ,
      dickeInner (opS n a0 a1 a2 a3 u) (opS n a0 a1 a2 a3 u)
        = dickeInner (opS n a0 a1 a2 a3 v) (opS n a0 a1 a2 a3 v) := by
    intro a0 a1 a2 a3
    rw [gram_exp, gram_exp]
    simp only [ev 0 0 0 (by norm_num), ev 0 1 0 (by norm_num), ev 1 0 0 (by norm_num),
      ev 0 0 1 (by norm_num), ev 0 2 0 (by norm_num), ev 1 1 0 (by norm_num), ev 0 1 1 (by norm_num),
      ev 1 0 1 (by norm_num), ev 0 0 2 (by norm_num), ev 2 0 0 (by norm_num)]
  let fam : Fin 8 → (Fin (n + 1) → ℂ) :=
    ![u, spinZ n u, spinPlus n u, spinMinus n u, v, spinZ n v, spinPlus n v, spinMinus n v]
  have hli : LinearIndependent ℂ fam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : opS n (g 0) (g 1) (g 2) (g 3) u + opS n (g 4) (g 5) (g 6) (g 7) v = 0 := by
      rw [← hg]
      simp only [opS, fam, Fin.sum_univ_eight]
      simp
      abel
    have hX : opS n (g 0) (g 1) (g 2) (g 3) u = 0 := by
      apply di_self_zero
      have h0 := congrArg (dickeInner (opS n (g 0) (g 1) (g 2) (g 3) u)) hsum
      rw [di_add_right, hcross] at h0
      simpa [dickeInner] using h0
    have hY : opS n (g 4) (g 5) (g 6) (g 7) v = 0 := by
      rw [hX] at hsum; simpa using hsum
    have hXv : opS n (g 0) (g 1) (g 2) (g 3) v = 0 := by
      apply di_self_zero
      rw [← hdiag, hX]; simp [dickeInner]
    have hYu : opS n (g 4) (g 5) (g 6) (g 7) u = 0 := by
      apply di_self_zero
      rw [hdiag, hY]; simp [dickeInner]
    obtain ⟨c0, c1, c2, c3⟩ := ker_lemma n _ _ _ _ u v hu hv huv hX hXv
    obtain ⟨d0, d1, d2, d3⟩ := ker_lemma n _ _ _ _ u v hu hv huv hYu hY
    intro i
    fin_cases i <;> simpa
  have := hli.fintype_card_le_finrank
  simp at this
  omega

end AirrW2PICodeN19

theorem solution (n : ℕ) (hn : n < 7) :
    ¬ ∃ u v : Fin (n + 1) → ℂ, AirrW2PICodeN19.IsPICode n 1 u v := AirrW2PICodeN19.main n hn
