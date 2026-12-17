-- Prove2me | solution 1 for LeeYangTensors.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:46:32.639583+00:00
-- url     : https://prove2.me/submissions/d916ce14-510f-4dc8-988b-cb9efdc87bfb

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Theorems.hex_a7.hex_ca.Thm_LeeYangTensors_theorem_2

open ComplexConjugate

open LeeYangTensors

namespace LYC2

/-- Splitting bit strings of length `n + n` into their two halves. -/
def appEquiv (n : ℕ) : (Fin n → Fin 2) × (Fin n → Fin 2) ≃ (Fin (n + n) → Fin 2) where
  toFun p := Fin.append p.1 p.2
  invFun v := (fun i => v (Fin.castAdd n i), fun i => v (Fin.natAdd n i))
  left_inv p := by
    rcases p with ⟨a, b⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact Fin.append_left a b i
    · exact Fin.append_right a b i
  right_inv v := by
    funext c
    refine Fin.addCases (fun i => ?_) (fun i => ?_) c
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ i

lemma flipBits_flipBits {n : ℕ} (x : Fin n → Fin 2) : flipBits (flipBits x) = x := by
  funext a
  unfold flipBits
  generalize x a = u
  fin_cases u <;> simp

lemma eq_flipBits_iff {n : ℕ} (x y : Fin n → Fin 2) : y = flipBits x ↔ x = flipBits y := by
  constructor
  · intro h
    rw [h, flipBits_flipBits]
  · intro h
    rw [h, flipBits_flipBits]

lemma mul_xAll_apply {k : ℕ} (F : QubitMatrix k) (a b : Fin k → Fin 2) :
    (F * xAll k) a b = F a (flipBits b) := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipBits b)]
  · simp [xAll, flipBits_flipBits]
  · intro c _ hc
    have : ¬ b = flipBits c := by
      intro h
      apply hc
      rw [h, flipBits_flipBits]
    simp [xAll, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma xAll_mul_apply {k : ℕ} (G : QubitMatrix k) (a b : Fin k → Fin 2) :
    (xAll k * G) a b = G (flipBits a) b := by
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (flipBits a)]
  · simp [xAll]
  · intro c _ hc
    simp [xAll, hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

end LYC2

open LYC2 in
theorem solution {k : ℕ} (F : QubitMatrix k) (hF : F ≠ 0)
    (hsym : F * xAll k = xAll k * F.map conj)
    (h57 : (1 / 4 : ℝ) * ∑ a, ∑ b, ‖F a b‖ ≤ ‖F 0 0‖) :
    IsLY 1 (opTensor F) := by
  have hentry : ∀ a b, F a (flipBits b) = conj (F (flipBits a) b) := by
    intro a b
    have h := congrFun (congrFun hsym a) b
    rw [mul_xAll_apply, xAll_mul_apply, Matrix.map_apply] at h
    exact h
  refine LeeYangTensors.theorem_2 (opTensor F) ?_ 1 (Or.inl rfl) ?_ ?_
  · intro h0
    apply hF
    ext a b
    have h := congrFun h0 (Fin.append a b)
    simp only [opTensor, Fin.append_left, Fin.append_right, Pi.zero_apply] at h
    simpa using h
  · intro w
    have ha : (fun i => flipBits w (Fin.castAdd k i)) = flipBits (fun i => w (Fin.castAdd k i)) :=
      rfl
    have hb : (fun i => flipBits w (Fin.natAdd k i)) = flipBits (fun i => w (Fin.natAdd k i)) :=
      rfl
    show F (fun i => flipBits w (Fin.castAdd k i)) (fun i => flipBits w (Fin.natAdd k i)) =
      1 * conj (F (fun i => w (Fin.castAdd k i)) (fun i => w (Fin.natAdd k i)))
    rw [ha, hb, one_mul, hentry, flipBits_flipBits]
  · have hsum : ∑ y, ‖opTensor F y‖ = ∑ a, ∑ b, ‖F a b‖ := by
      rw [← (appEquiv k).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
      simp only [appEquiv, Equiv.coe_fn_mk, opTensor, Fin.append_left, Fin.append_right]
    rw [hsum]
    exact h57
