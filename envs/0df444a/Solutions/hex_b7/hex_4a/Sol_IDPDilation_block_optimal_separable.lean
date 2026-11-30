-- Prove2me | solution 1 for IDPDilation.block_optimal_separable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:28.702336+00:00
-- url     : https://prove2.me/submissions/fcdac0aa-9db1-4582-b4fd-1e8619e635b6

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

lemma bos_eval_ne_bot {n : ℕ} (g : SepConvexExt n) (x : Fin n → ℝ) : g.eval x ≠ ⊥ := by
  unfold SepConvexExt.eval
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr ⟨g.no_bot a (x a), ih⟩

lemma bos_cancel_right (a b c : EReal) (hc1 : c ≠ ⊤) (hc2 : c ≠ ⊥) (h : a + c ≤ b + c) :
    a ≤ b := by
  induction c using EReal.rec with
  | bot => exact absurd rfl hc2
  | top => exact absurd rfl hc1
  | coe c =>
    induction a using EReal.rec with
    | bot => exact bot_le
    | top =>
      induction b using EReal.rec with
      | bot => simp at h
      | top => exact le_rfl
      | coe b =>
        exfalso
        rw [EReal.top_add_coe, ← EReal.coe_add, top_le_iff] at h
        exact EReal.coe_ne_top _ h
    | coe a =>
      induction b using EReal.rec with
      | bot => simp at h
      | top => exact le_top
      | coe b =>
        rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
        exact EReal.coe_le_coe_iff.mpr (by linarith)

lemma bos_cancel_left (a b c : EReal) (hc1 : c ≠ ⊤) (hc2 : c ≠ ⊥) (h : c + a ≤ c + b) :
    a ≤ b := by
  rw [add_comm c a, add_comm c b] at h
  exact bos_cancel_right a b c hc1 hc2 h

theorem solution {m1 m2 n1 n2 : ℕ}
    (A1 : Matrix (Fin m1) (Fin n1) ℤ) (A2 : Matrix (Fin m2) (Fin n2) ℤ)
    (A : Matrix (Fin (m1 + m2)) (Fin (n1 + n2)) ℤ)
    (hA11 : ∀ i j, A (Fin.castAdd m2 i) (Fin.castAdd n2 j) = A1 i j)
    (hA12 : ∀ i j, A (Fin.castAdd m2 i) (Fin.natAdd n1 j) = 0)
    (hA21 : ∀ i j, A (Fin.natAdd m1 i) (Fin.castAdd n2 j) = 0)
    (hA22 : ∀ i j, A (Fin.natAdd m1 i) (Fin.natAdd n1 j) = A2 i j)
    (f1 : SepConvexExt n1) (f2 : SepConvexExt n2) (f : SepConvexExt (n1 + n2))
    (hf1 : ∀ j, f.coord (Fin.castAdd n2 j) = f1.coord j)
    (hf2 : ∀ j, f.coord (Fin.natAdd n1 j) = f2.coord j)
    (b1 : Fin m1 → ℤ) (b2 : Fin m2 → ℤ) (x1 : Fin n1 → ℤ) (x2 : Fin n2 → ℤ)
    (hx1 : (fun i => ∑ j, A1 i j * x1 j) = b1) (hx2 : (fun i => ∑ j, A2 i j * x2 j) = b2)
    (hfin1 : f1.eval (castVec x1) ≠ ⊤) (hfin2 : f2.eval (castVec x2) ≠ ⊤) :
    (∀ x : Fin (n1 + n2) → ℤ, (fun i => ∑ j, A i j * x j) = Fin.append b1 b2 →
        f.eval (castVec (Fin.append x1 x2)) ≤ f.eval (castVec x)) ↔
      ((∀ y : Fin n1 → ℤ, (fun i => ∑ j, A1 i j * y j) = b1 →
          f1.eval (castVec x1) ≤ f1.eval (castVec y)) ∧
        ∀ y : Fin n2 → ℤ, (fun i => ∑ j, A2 i j * y j) = b2 →
          f2.eval (castVec x2) ≤ f2.eval (castVec y)) := by
  have hrow1 : ∀ (x : Fin (n1 + n2) → ℤ) (i : Fin m1),
      ∑ j, A (Fin.castAdd m2 i) j * x j = ∑ j, A1 i j * x (Fin.castAdd n2 j) := by
    intro x i
    rw [Fin.sum_univ_add]
    simp [hA11, hA12]
  have hrow2 : ∀ (x : Fin (n1 + n2) → ℤ) (i : Fin m2),
      ∑ j, A (Fin.natAdd m1 i) j * x j = ∑ j, A2 i j * x (Fin.natAdd n1 j) := by
    intro x i
    rw [Fin.sum_univ_add]
    simp [hA21, hA22]
  have heval : ∀ x : Fin (n1 + n2) → ℤ, f.eval (castVec x) =
      f1.eval (castVec (fun j => x (Fin.castAdd n2 j))) +
        f2.eval (castVec (fun j => x (Fin.natAdd n1 j))) := by
    intro x
    unfold SepConvexExt.eval
    rw [Fin.sum_univ_add]
    simp [castVec, hf1, hf2]
  have hsys : ∀ (y1 : Fin n1 → ℤ) (y2 : Fin n2 → ℤ),
      (fun i => ∑ j, A1 i j * y1 j) = b1 → (fun i => ∑ j, A2 i j * y2 j) = b2 →
      (fun i => ∑ j, A i j * Fin.append y1 y2 j) = Fin.append b1 b2 := by
    intro y1 y2 h1 h2
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [hrow1]
      simpa [Fin.append_left] using congrFun h1 i
    · rw [hrow2]
      simpa [Fin.append_right] using congrFun h2 i
  have hev : ∀ (y1 : Fin n1 → ℤ) (y2 : Fin n2 → ℤ),
      f.eval (castVec (Fin.append y1 y2)) = f1.eval (castVec y1) + f2.eval (castVec y2) := by
    intro y1 y2
    rw [heval]
    simp [Fin.append_left, Fin.append_right]
  constructor
  · intro h
    refine ⟨fun y hy => ?_, fun y hy => ?_⟩
    · have := h _ (hsys y x2 hy hx2)
      rw [hev, hev] at this
      exact bos_cancel_right _ _ _ hfin2 (bos_eval_ne_bot _ _) this
    · have := h _ (hsys x1 y hx1 hy)
      rw [hev, hev] at this
      exact bos_cancel_left _ _ _ hfin1 (bos_eval_ne_bot _ _) this
  · rintro ⟨h1, h2⟩ x hx
    rw [hev, heval]
    apply add_le_add
    · apply h1
      funext i
      have := congrFun hx (Fin.castAdd m2 i)
      rw [hrow1] at this
      simpa [Fin.append_left] using this
    · apply h2
      funext i
      have := congrFun hx (Fin.natAdd m1 i)
      rw [hrow2] at this
      simpa [Fin.append_right] using this
