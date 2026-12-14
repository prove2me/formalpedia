-- Prove2me | solution 1 for MatMulPolyBarrier.Operational.proposition_5_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:31:00.272172+00:00
-- url     : https://prove2.me/submissions/b5399358-4fd1-4c45-b4e2-de6d8d43b51d

import Mathlib
import Definitions.hex_48.hex_55.Def_MatMulPolyBarrier_Operational_FExpr
import Definitions.hex_5b.hex_e5.Def_MatMulPolyBarrier_Operational_Fstar

set_option autoImplicit false

open MatMulPolyBarrier.Operational

namespace P2M_7f5e92bb

open MatMulPolyBarrier.Operational MatMulPolyBarrier.Operational.FExpr

lemma theta_lt_one {θ : Fin 3 → ℝ} (hθ : InTheta θ) (s : Fin 3) : θ s < 1 := by
  obtain ⟨hpos, hsum⟩ := hθ
  have h0 := hpos 0
  have h1 := hpos 1
  have h2 := hpos 2
  fin_cases s <;> simp <;> linarith

lemma acoord_one {θ : Fin 3 → ℝ} (hθ : InTheta θ) (d : Fin 3 → ℝ) (s : Fin 3) (hd : d s = 1) :
    Acoord θ d s = 1 := by
  have := theta_lt_one hθ s
  unfold Acoord
  rw [hd]
  exact div_self (by linarith)

lemma acoord_ge_one {θ : Fin 3 → ℝ} (hθ : InTheta θ) (d : Fin 3 → ℝ) (s : Fin 3)
    (hd : 1 ≤ d s) : 1 ≤ Acoord θ d s := by
  have := theta_lt_one hθ s
  unfold Acoord
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma acoord_gt_one {θ : Fin 3 → ℝ} (hθ : InTheta θ) (d : Fin 3 → ℝ) (s : Fin 3)
    (hd : 1 < d s) : 1 < Acoord θ d s := by
  have := theta_lt_one hθ s
  unfold Acoord
  rw [lt_div_iff₀ (by linarith)]
  linarith

lemma combo {θ : Fin 3 → ℝ} (hθ : InTheta θ) (d : Fin 3 → ℝ) (j : Fin 3) :
    θ j * 1 + (1 - θ j) * Acoord θ d j = d j := by
  have := theta_lt_one hθ j
  have hne : (1 - θ j) ≠ 0 := by linarith
  unfold Acoord
  field_simp
  ring

lemma fin_e11 : (1 : Fin 3) + 1 = 2 := rfl
lemma fin_e12 : (1 : Fin 3) + 2 = 0 := rfl

lemma ftri_111 (θ : Fin 3 → ℝ) (hθ : InTheta θ) : FstarTriple θ ![1, 1, 1] = 1 := by
  have hmax : maxIdx ![(1 : ℝ), 1, 1] = 0 := by
    unfold maxIdx; simp
  have hA1 : Acoord θ ![(1 : ℝ), 1, 1] 1 = 1 := acoord_one hθ _ 1 (by simp)
  have hA2 : Acoord θ ![(1 : ℝ), 1, 1] 2 = 1 := acoord_one hθ _ 2 (by simp)
  have hI : idxI θ ![(1 : ℝ), 1, 1] = 1 := by
    unfold idxI; rw [hmax, zero_add, zero_add, hA1, hA2]; simp
  have hJ : idxJ θ ![(1 : ℝ), 1, 1] = 2 := by
    unfold idxJ; rw [hmax, zero_add, zero_add, hA1, hA2]; simp
  unfold FstarTriple
  rw [hI, hJ, hA1, hA2]
  simp

lemma ftri_n1n (θ : Fin 3 → ℝ) (hθ : InTheta θ) (n : ℝ) (hn : 1 ≤ n) :
    FstarTriple θ ![n, 1, n] = n ^ pExp θ 1 := by
  have hmax : maxIdx ![n, 1, n] = 0 := by
    unfold maxIdx; simp [hn]
  have hA1 : Acoord θ ![n, 1, n] 1 = 1 := acoord_one hθ _ 1 (by simp)
  have hA2 : 1 ≤ Acoord θ ![n, 1, n] 2 := acoord_ge_one hθ _ 2 (by simpa using hn)
  have hI : idxI θ ![n, 1, n] = 1 := by
    unfold idxI; rw [hmax, zero_add, zero_add, hA1]; simp [hA2]
  have hJ : idxJ θ ![n, 1, n] = 2 := by
    unfold idxJ; rw [hmax, zero_add, zero_add, hA1]; simp [hA2]
  unfold FstarTriple
  rw [hI, hJ, hA1, combo hθ]
  simp

lemma ftri_nn1 (θ : Fin 3 → ℝ) (hθ : InTheta θ) (n : ℝ) (hn : 1 ≤ n) :
    FstarTriple θ ![n, n, 1] = n ^ pExp θ 2 := by
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [ftri_111 θ hθ]; simp
  have hmax : maxIdx ![n, n, 1] = 0 := by
    unfold maxIdx; simp [hn]
  have hA1 : 1 < Acoord θ ![n, n, 1] 1 := acoord_gt_one hθ _ 1 (by simpa using h)
  have hA2 : Acoord θ ![n, n, 1] 2 = 1 := acoord_one hθ _ 2 (by simp)
  have hI : idxI θ ![n, n, 1] = 2 := by
    unfold idxI; rw [hmax, zero_add, zero_add, hA2]; simp [not_le.mpr hA1]
  have hJ : idxJ θ ![n, n, 1] = 1 := by
    unfold idxJ; rw [hmax, zero_add, zero_add, hA2]; simp [not_le.mpr hA1]
  unfold FstarTriple
  rw [hI, hJ, hA2, combo hθ]
  simp

lemma ftri_1nn (θ : Fin 3 → ℝ) (hθ : InTheta θ) (n : ℝ) (hn : 1 ≤ n) :
    FstarTriple θ ![1, n, n] = n ^ pExp θ 0 := by
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [ftri_111 θ hθ]; simp
  have hmax : maxIdx ![1, n, n] = 1 := by
    unfold maxIdx; simp [not_le.mpr h]
  have hA2 : 1 < Acoord θ ![1, n, n] 2 := acoord_gt_one hθ _ 2 (by simpa using h)
  have hA0 : Acoord θ ![1, n, n] 0 = 1 := acoord_one hθ _ 0 (by simp)
  have hI : idxI θ ![1, n, n] = 0 := by
    unfold idxI; rw [hmax, fin_e11, fin_e12, hA0]; simp [not_le.mpr hA2]
  have hJ : idxJ θ ![1, n, n] = 2 := by
    unfold idxJ; rw [hmax, fin_e11, fin_e12, hA0]; simp [not_le.mpr hA2]
  unfold FstarTriple
  rw [hI, hJ, hA0, combo hθ]
  simp


lemma fstar_mm (θ : Fin 3 → ℝ) (hθ : InTheta θ) (n₁ n₂ n₃ : ℕ) (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂)
    (h₃ : 1 ≤ n₃) :
    Fstar θ (mm n₁ n₂ n₃) =
      (n₁ : ℝ) ^ pExp θ 1 * (n₂ : ℝ) ^ pExp θ 2 * (n₃ : ℝ) ^ pExp θ 0 := by
  simp only [mm, Fstar, Nat.cast_one]
  rw [ftri_n1n θ hθ _ (by exact_mod_cast h₁), ftri_nn1 θ hθ _ (by exact_mod_cast h₂),
    ftri_1nn θ hθ _ (by exact_mod_cast h₃)]

lemma fstar_unitCopies (θ : Fin 3 → ℝ) (hθ : InTheta θ) (m : ℕ) :
    Fstar θ (unitCopies m) = m + 1 := by
  induction m with
  | zero =>
    simp only [unitCopies, unitOne, Fstar, Nat.cast_one]
    rw [ftri_111 θ hθ]; simp
  | succ m ih =>
    simp only [unitCopies, unitOne, Fstar, Nat.cast_one] at ih ⊢
    rw [ih, ftri_111 θ hθ]; push_cast; ring

lemma fstar_unitR (θ : Fin 3 → ℝ) (hθ : InTheta θ) (r : ℕ) (hr : 1 ≤ r) :
    Fstar θ (unitR r) = r := by
  unfold unitR
  rw [fstar_unitCopies θ hθ, Nat.cast_sub hr]
  push_cast; ring

lemma wf_mm (n₁ n₂ n₃ : ℕ) (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) (h₃ : 1 ≤ n₃) :
    (mm n₁ n₂ n₃).WF := by
  have h1 : (1 : ℝ) ≤ n₁ := by exact_mod_cast h₁
  have h2 : (1 : ℝ) ≤ n₂ := by exact_mod_cast h₂
  have h3 : (1 : ℝ) ≤ n₃ := by exact_mod_cast h₃
  simp only [mm, WF, IsAdmissible, Nat.cast_one]
  refine ⟨⟨⟨h1, le_rfl, h1, ?_⟩, ⟨h2, h2, le_rfl, ?_⟩⟩, ⟨le_rfl, h3, h3, ?_⟩⟩
  · rw [max_eq_left h1, max_self]; ring
  · rw [max_self, max_eq_left h2]; ring
  · rw [max_eq_right h3, max_self]; ring

lemma wf_unitCopies (m : ℕ) : (unitCopies m).WF := by
  induction m with
  | zero =>
    simp only [unitCopies, unitOne, WF, IsAdmissible, Nat.cast_one]
    norm_num
  | succ m ih =>
    refine ⟨ih, ?_⟩
    simp only [unitOne, WF, IsAdmissible, Nat.cast_one]
    norm_num

lemma wf_unitR (r : ℕ) : (unitR r).WF := wf_unitCopies _

/-- The basic inequality obtained from monotonicity of `F⋆_θ`. -/
lemma basic_ineq (R : FExpr → FExpr → Prop) (n₁ n₂ n₃ r : ℕ) (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂)
    (h₃ : 1 ≤ n₃) (hr : 1 ≤ r) (hR : R (mm n₁ n₂ n₃) (unitR r)) (θ : Fin 3 → ℝ)
    (hθ : InTheta θ)
    (hmono : ∀ T S : FExpr, T.WF → S.WF → R T S → Fstar θ T ≤ Fstar θ S) :
    (n₁ : ℝ) ^ pExp θ 1 * (n₂ : ℝ) ^ pExp θ 2 * (n₃ : ℝ) ^ pExp θ 0 ≤ r := by
  have := hmono _ _ (wf_mm n₁ n₂ n₃ h₁ h₂ h₃) (wf_unitR r) hR
  rwa [fstar_mm θ hθ n₁ n₂ n₃ h₁ h₂ h₃, fstar_unitR θ hθ r hr] at this

lemma log_ineq (R : FExpr → FExpr → Prop) (n₁ n₂ n₃ r : ℕ) (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂)
    (h₃ : 1 ≤ n₃) (hr : 1 ≤ r) (hR : R (mm n₁ n₂ n₃) (unitR r)) (θ : Fin 3 → ℝ)
    (hθ : InTheta θ)
    (hmono : ∀ T S : FExpr, T.WF → S.WF → R T S → Fstar θ T ≤ Fstar θ S) :
    pExp θ 1 * Real.logb 2 n₁ + pExp θ 2 * Real.logb 2 n₂ + pExp θ 0 * Real.logb 2 n₃ ≤
      Real.logb 2 r := by
  have hb := basic_ineq R n₁ n₂ n₃ r h₁ h₂ h₃ hr hR θ hθ hmono
  have p1 : (0 : ℝ) < n₁ := by exact_mod_cast h₁
  have p2 : (0 : ℝ) < n₂ := by exact_mod_cast h₂
  have p3 : (0 : ℝ) < n₃ := by exact_mod_cast h₃
  have q1 : (0 : ℝ) < (n₁ : ℝ) ^ pExp θ 1 := Real.rpow_pos_of_pos p1 _
  have q2 : (0 : ℝ) < (n₂ : ℝ) ^ pExp θ 2 := Real.rpow_pos_of_pos p2 _
  have q3 : (0 : ℝ) < (n₃ : ℝ) ^ pExp θ 0 := Real.rpow_pos_of_pos p3 _
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hb
  rw [Real.logb_mul (by positivity) q3.ne', Real.logb_mul q1.ne' q2.ne',
    Real.logb_rpow_eq_mul_logb_of_pos p1, Real.logb_rpow_eq_mul_logb_of_pos p2,
    Real.logb_rpow_eq_mul_logb_of_pos p3] at hl
  linarith


lemma pExp0 (θ : Fin 3 → ℝ) : pExp θ 0 = θ 0 / ((1 - θ 1) * (1 - θ 2)) := rfl
lemma pExp1 (θ : Fin 3 → ℝ) : pExp θ 1 = θ 1 / ((1 - θ 2) * (1 - θ 0)) := rfl
lemma pExp2 (θ : Fin 3 → ℝ) : pExp θ 2 = θ 2 / ((1 - θ 0) * (1 - θ 1)) := rfl

lemma val_a (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    t / ((1 - (1 - t) / 2) * (1 - (1 - t) / 2)) = 4 * t / (1 + t) ^ 2 := by
  have q : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  have hne : 1 + t ≠ 0 := by linarith
  rw [q]
  field_simp
  ring

lemma val_b (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) / 2 / ((1 - (1 - t) / 2) * (1 - t)) = 1 / (1 + t) := by
  have q : 1 - (1 - t) / 2 = (1 + t) / 2 := by ring
  have hne : 1 + t ≠ 0 := by linarith
  have hne' : 1 - t ≠ 0 := by linarith
  rw [q]
  field_simp

lemma val_c (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (1 - t) / 2 / ((1 - t) * (1 - (1 - t) / 2)) = 1 / (1 + t) := by
  rw [mul_comm]
  exact val_b t ht0 ht1

lemma case1_pos0 (L₁ L₂ L₃ L t : ℝ) (h3 : 0 ≤ L₃) (ht0 : 0 < t) (ht1 : t < 1)
    (key : ∀ θ : Fin 3 → ℝ, InTheta θ → pExp θ 1 * L₁ + pExp θ 2 * L₂ + pExp θ 0 * L₃ ≤ L) :
    L₁ + L₂ ≤ L * (1 + t) := by
  have hθ : InTheta ![t, (1 - t) / 2, (1 - t) / 2] := by
    refine ⟨?_, ?_⟩
    · intro s; fin_cases s <;> simp <;> linarith
    · show t + (1 - t) / 2 + (1 - t) / 2 = 1; ring
  have hk := key _ hθ
  have h1t : 0 < 1 + t := by linarith
  have e0 : pExp ![t, (1 - t) / 2, (1 - t) / 2] 0 = 4 * t / (1 + t) ^ 2 := by
    rw [pExp0]; exact val_a t ht0 ht1
  have e1 : pExp ![t, (1 - t) / 2, (1 - t) / 2] 1 = 1 / (1 + t) := by
    rw [pExp1]; exact val_b t ht0 ht1
  have e2 : pExp ![t, (1 - t) / 2, (1 - t) / 2] 2 = 1 / (1 + t) := by
    rw [pExp2]; exact val_c t ht0 ht1
  rw [e0, e1, e2] at hk
  have hnn : 0 ≤ 4 * t / (1 + t) ^ 2 * L₃ := by positivity
  have : (L₁ + L₂) / (1 + t) ≤ L := by
    have : (L₁ + L₂) / (1 + t) = 1 / (1 + t) * L₁ + 1 / (1 + t) * L₂ := by ring
    linarith
  rwa [div_le_iff₀ h1t] at this

lemma case1_pos1 (L₁ L₂ L₃ L t : ℝ) (h1 : 0 ≤ L₁) (ht0 : 0 < t) (ht1 : t < 1)
    (key : ∀ θ : Fin 3 → ℝ, InTheta θ → pExp θ 1 * L₁ + pExp θ 2 * L₂ + pExp θ 0 * L₃ ≤ L) :
    L₂ + L₃ ≤ L * (1 + t) := by
  have hθ : InTheta ![(1 - t) / 2, t, (1 - t) / 2] := by
    refine ⟨?_, ?_⟩
    · intro s; fin_cases s <;> simp <;> linarith
    · show (1 - t) / 2 + t + (1 - t) / 2 = 1; ring
  have hk := key _ hθ
  have h1t : 0 < 1 + t := by linarith
  have e1 : pExp ![(1 - t) / 2, t, (1 - t) / 2] 1 = 4 * t / (1 + t) ^ 2 := by
    rw [pExp1]; exact val_a t ht0 ht1
  have e2 : pExp ![(1 - t) / 2, t, (1 - t) / 2] 2 = 1 / (1 + t) := by
    rw [pExp2]; exact val_b t ht0 ht1
  have e0 : pExp ![(1 - t) / 2, t, (1 - t) / 2] 0 = 1 / (1 + t) := by
    rw [pExp0]; exact val_c t ht0 ht1
  rw [e0, e1, e2] at hk
  have hnn : 0 ≤ 4 * t / (1 + t) ^ 2 * L₁ := by positivity
  have : (L₂ + L₃) / (1 + t) ≤ L := by
    have : (L₂ + L₃) / (1 + t) = 1 / (1 + t) * L₂ + 1 / (1 + t) * L₃ := by ring
    linarith
  rwa [div_le_iff₀ h1t] at this

lemma case1_pos2 (L₁ L₂ L₃ L t : ℝ) (h2 : 0 ≤ L₂) (ht0 : 0 < t) (ht1 : t < 1)
    (key : ∀ θ : Fin 3 → ℝ, InTheta θ → pExp θ 1 * L₁ + pExp θ 2 * L₂ + pExp θ 0 * L₃ ≤ L) :
    L₁ + L₃ ≤ L * (1 + t) := by
  have hθ : InTheta ![(1 - t) / 2, (1 - t) / 2, t] := by
    refine ⟨?_, ?_⟩
    · intro s; fin_cases s <;> simp <;> linarith
    · show (1 - t) / 2 + (1 - t) / 2 + t = 1; ring
  have hk := key _ hθ
  have h1t : 0 < 1 + t := by linarith
  have e2 : pExp ![(1 - t) / 2, (1 - t) / 2, t] 2 = 4 * t / (1 + t) ^ 2 := by
    rw [pExp2]; exact val_a t ht0 ht1
  have e0 : pExp ![(1 - t) / 2, (1 - t) / 2, t] 0 = 1 / (1 + t) := by
    rw [pExp0]; exact val_b t ht0 ht1
  have e1 : pExp ![(1 - t) / 2, (1 - t) / 2, t] 1 = 1 / (1 + t) := by
    rw [pExp1]; exact val_c t ht0 ht1
  rw [e0, e1, e2] at hk
  have hnn : 0 ≤ 4 * t / (1 + t) ^ 2 * L₂ := by positivity
  have : (L₁ + L₃) / (1 + t) ≤ L := by
    have : (L₁ + L₃) / (1 + t) = 1 / (1 + t) * L₁ + 1 / (1 + t) * L₃ := by ring
    linarith
  rwa [div_le_iff₀ h1t] at this

lemma case2 (L₁ L₂ L₃ L : ℝ) (hp1 : 0 < L₁) (hp2 : 0 < L₂) (hp3 : 0 < L₃)
    (n0 : 0 < L₃ * (L₁ + L₂) - L₁ * L₂) (n1 : 0 < L₁ * (L₂ + L₃) - L₂ * L₃)
    (n2 : 0 < L₂ * (L₃ + L₁) - L₃ * L₁)
    (key : ∀ θ : Fin 3 → ℝ, InTheta θ → pExp θ 1 * L₁ + pExp θ 2 * L₂ + pExp θ 0 * L₃ ≤ L) :
    (L₁ * L₂ + L₂ * L₃ + L₃ * L₁) ^ 2 / (4 * (L₁ * L₂ * L₃)) ≤ L := by
  have hS : 0 < L₁ * L₂ + L₂ * L₃ + L₃ * L₁ := by positivity
  have hSne := hS.ne'
  set S := L₁ * L₂ + L₂ * L₃ + L₃ * L₁ with hSdef
  set θ : Fin 3 → ℝ := ![(L₃ * (L₁ + L₂) - L₁ * L₂) / S, (L₁ * (L₂ + L₃) - L₂ * L₃) / S,
    (L₂ * (L₃ + L₁) - L₃ * L₁) / S] with hθdef
  have t0 : θ 0 = (L₃ * (L₁ + L₂) - L₁ * L₂) / S := rfl
  have t1 : θ 1 = (L₁ * (L₂ + L₃) - L₂ * L₃) / S := rfl
  have t2 : θ 2 = (L₂ * (L₃ + L₁) - L₃ * L₁) / S := rfl
  have hθ : InTheta θ := by
    refine ⟨?_, ?_⟩
    · intro s
      fin_cases s
      · show 0 < θ 0
        rw [t0]; positivity
      · show 0 < θ 1
        rw [t1]; positivity
      · show 0 < θ 2
        rw [t2]; positivity
    · rw [t0, t1, t2]; field_simp; rw [hSdef]; ring
  have hk := key θ hθ
  have e0 : 1 - θ 0 = 2 * (L₁ * L₂) / S := by rw [t0]; field_simp; rw [hSdef]; ring
  have e1 : 1 - θ 1 = 2 * (L₂ * L₃) / S := by rw [t1]; field_simp; rw [hSdef]; ring
  have e2 : 1 - θ 2 = 2 * (L₃ * L₁) / S := by rw [t2]; field_simp; rw [hSdef]; ring
  have hval : pExp θ 1 * L₁ + pExp θ 2 * L₂ + pExp θ 0 * L₃ = S ^ 2 / (4 * (L₁ * L₂ * L₃)) := by
    rw [pExp0, pExp1, pExp2, e0, e1, e2, t0, t1, t2]
    field_simp
    rw [hSdef]
    ring
  linarith

end P2M_7f5e92bb

theorem solution (R : FExpr → FExpr → Prop) (hrefl : ∀ T : FExpr, T.WF → R T T)
    (htrans : ∀ T U S : FExpr, T.WF → U.WF → S.WF → R T U → R U S → R T S)
    (n₁ n₂ n₃ r : ℕ) (h₁ : 1 ≤ n₁) (h₂ : 1 ≤ n₂) (h₃ : 1 ≤ n₃) (hr : 1 ≤ r)
    (hR : R (mm n₁ n₂ n₃) (unitR r)) :
    ((∀ θ : Fin 3 → ℝ, InTheta θ →
        ∀ T S : FExpr, T.WF → S.WF → R T S → Fstar θ T ≤ Fstar θ S) →
      ∀ a b c : ℝ, b ≤ a → c ≤ b →
        ({a, b, c} : Multiset ℝ) =
          {Real.logb 2 (n₁ : ℝ), Real.logb 2 (n₂ : ℝ), Real.logb 2 (n₃ : ℝ)} →
        (c * (a + b) ≤ a * b → a + b ≤ Real.logb 2 (r : ℝ)) ∧
        (a * b < c * (a + b) →
          (a * b + b * c + c * a) ^ 2 / (4 * a * b * c) ≤ Real.logb 2 (r : ℝ))) ∧
    (n₁ = n₂ → n₂ = n₃ →
      (∀ T S : FExpr, T.WF → S.WF → R T S →
        Fstar ![1 / 3, 1 / 3, 1 / 3] T ≤ Fstar ![1 / 3, 1 / 3, 1 / 3] S) →
      (n₁ : ℝ) ^ ((9 : ℝ) / 4) ≤ (r : ℝ)) := by
  constructor
  · intro hmono a b c hba hcb hms
    have key : ∀ θ : Fin 3 → ℝ, InTheta θ →
        pExp θ 1 * Real.logb 2 (n₁ : ℝ) + pExp θ 2 * Real.logb 2 (n₂ : ℝ) +
          pExp θ 0 * Real.logb 2 (n₃ : ℝ) ≤ Real.logb 2 (r : ℝ) :=
      fun θ hθ => P2M_7f5e92bb.log_ineq R n₁ n₂ n₃ r h₁ h₂ h₃ hr hR θ hθ (hmono θ hθ)
    have hL1 : 0 ≤ Real.logb 2 (n₁ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast h₁)
    have hL2 : 0 ≤ Real.logb 2 (n₂ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast h₂)
    have hL3 : 0 ≤ Real.logb 2 (n₃ : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast h₃)
    have hL0 : 0 ≤ Real.logb 2 (r : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hr)
    generalize Real.logb 2 (n₁ : ℝ) = L₁ at *
    generalize Real.logb 2 (n₂ : ℝ) = L₂ at *
    generalize Real.logb 2 (n₃ : ℝ) = L₃ at *
    generalize Real.logb 2 (r : ℝ) = L at *
    have hsum : a + b + c = L₁ + L₂ + L₃ := by
      have := congrArg Multiset.sum hms
      simp at this
      linarith
    have hsq : a ^ 2 + b ^ 2 + c ^ 2 = L₁ ^ 2 + L₂ ^ 2 + L₃ ^ 2 := by
      have := congrArg (fun s => (s.map (fun x : ℝ => x ^ 2)).sum) hms
      simp at this
      linarith
    have hprod : a * b * c = L₁ * L₂ * L₃ := by
      have := congrArg Multiset.prod hms
      simp at this
      linear_combination this
    have he2 : a * b + b * c + c * a = L₁ * L₂ + L₂ * L₃ + L₃ * L₁ := by
      linear_combination (1 / 2 : ℝ) * (a + b + c + L₁ + L₂ + L₃) * hsum - (1 / 2 : ℝ) * hsq
    have hmemc : c = L₁ ∨ c = L₂ ∨ c = L₃ := by
      have : c ∈ ({L₁, L₂, L₃} : Multiset ℝ) := by rw [← hms]; simp
      simpa using this
    have hmem : ∀ x, x ∈ ({L₁, L₂, L₃} : Multiset ℝ) → x = a ∨ x = b ∨ x = c := by
      intro x hx
      rw [← hms] at hx
      simpa using hx
    have hm1 := hmem L₁ (by simp)
    have hm2 := hmem L₂ (by simp)
    have hm3 := hmem L₃ (by simp)
    have hc0 : 0 ≤ c := by
      rcases hmemc with h | h | h <;> rw [h] <;> assumption
    constructor
    · intro _
      have hab_t : ∀ t : ℝ, 0 < t → t < 1 → a + b ≤ L * (1 + t) := by
        intro t ht0 ht1
        rcases hmemc with h | h | h
        · have := P2M_7f5e92bb.case1_pos1 L₁ L₂ L₃ L t hL1 ht0 ht1 key
          linarith
        · have := P2M_7f5e92bb.case1_pos2 L₁ L₂ L₃ L t hL2 ht0 ht1 key
          linarith
        · have := P2M_7f5e92bb.case1_pos0 L₁ L₂ L₃ L t hL3 ht0 ht1 key
          linarith
      by_contra hcon
      rw [not_le] at hcon
      have hδ : 0 < a + b - L := by linarith
      have hden : 0 < 2 * (a + b) + 2 := by linarith
      have ht0 : 0 < (a + b - L) / (2 * (a + b) + 2) := div_pos hδ hden
      have ht1 : (a + b - L) / (2 * (a + b) + 2) < 1 := by
        rw [div_lt_one hden]; linarith
      have h1 := hab_t _ ht0 ht1
      have h2 : L * ((a + b - L) / (2 * (a + b) + 2)) < a + b - L := by
        rw [mul_div_assoc', div_lt_iff₀ hden]
        nlinarith [mul_pos hδ (show 0 < 2 * (a + b) + 2 - L by linarith)]
      have h3 : L * (1 + (a + b - L) / (2 * (a + b) + 2)) =
          L + L * ((a + b - L) / (2 * (a + b) + 2)) := by ring
      linarith
    · intro hlt
      have hb0 : 0 ≤ b := hc0.trans hcb
      have ha0 : 0 ≤ a := hb0.trans hba
      have hcpos : 0 < c := by
        rcases eq_or_lt_of_le hc0 with h | h
        · rw [← h] at hlt
          nlinarith [mul_nonneg ha0 hb0]
        · exact h
      have hbpos : 0 < b := lt_of_lt_of_le hcpos hcb
      have hapos : 0 < a := lt_of_lt_of_le hbpos hba
      have hg : ∀ x, x = a ∨ x = b ∨ x = c →
          0 < 2 * x * (a + b + c - x) - (a * b + b * c + c * a) := by
        intro x hx
        rcases hx with rfl | rfl | rfl
        · nlinarith [mul_nonneg hbpos.le (sub_nonneg.2 (hcb.trans hba)), mul_pos hapos hcpos]
        · nlinarith [mul_nonneg hapos.le (sub_nonneg.2 hcb), mul_pos hbpos hcpos]
        · nlinarith
      have hpos : ∀ x, x = a ∨ x = b ∨ x = c → 0 < x := by
        intro x hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have n0 : 0 < L₃ * (L₁ + L₂) - L₁ * L₂ := by
        have h := hg L₃ hm3
        have e : L₃ * (L₁ + L₂) - L₁ * L₂ =
            2 * L₃ * (a + b + c - L₃) - (a * b + b * c + c * a) := by
          linear_combination (-2 * L₃) * hsum + he2
        linarith
      have n1 : 0 < L₁ * (L₂ + L₃) - L₂ * L₃ := by
        have h := hg L₁ hm1
        have e : L₁ * (L₂ + L₃) - L₂ * L₃ =
            2 * L₁ * (a + b + c - L₁) - (a * b + b * c + c * a) := by
          linear_combination (-2 * L₁) * hsum + he2
        linarith
      have n2 : 0 < L₂ * (L₃ + L₁) - L₃ * L₁ := by
        have h := hg L₂ hm2
        have e : L₂ * (L₃ + L₁) - L₃ * L₁ =
            2 * L₂ * (a + b + c - L₂) - (a * b + b * c + c * a) := by
          linear_combination (-2 * L₂) * hsum + he2
        linarith
      have hc2 := P2M_7f5e92bb.case2 L₁ L₂ L₃ L (hpos L₁ hm1) (hpos L₂ hm2) (hpos L₃ hm3)
        n0 n1 n2 key
      have e4 : 4 * a * b * c = 4 * (L₁ * L₂ * L₃) := by rw [← hprod]; ring
      rw [he2, e4]
      exact hc2
  · intro e12 e23 hmono
    subst e12
    subst e23
    have hθ : InTheta ![1 / 3, 1 / 3, 1 / 3] := by
      refine ⟨?_, ?_⟩
      · intro s; fin_cases s <;> simp
      · show (1 : ℝ) / 3 + 1 / 3 + 1 / 3 = 1; norm_num
    have hb := P2M_7f5e92bb.basic_ineq R n₁ n₁ n₁ r h₁ h₁ h₁ hr hR _ hθ hmono
    have q0 : pExp ![1 / 3, 1 / 3, 1 / 3] 0 = 3 / 4 := by
      rw [P2M_7f5e92bb.pExp0]
      show (1 : ℝ) / 3 / ((1 - 1 / 3) * (1 - 1 / 3)) = 3 / 4
      norm_num
    have q1 : pExp ![1 / 3, 1 / 3, 1 / 3] 1 = 3 / 4 := by
      rw [P2M_7f5e92bb.pExp1]
      show (1 : ℝ) / 3 / ((1 - 1 / 3) * (1 - 1 / 3)) = 3 / 4
      norm_num
    have q2 : pExp ![1 / 3, 1 / 3, 1 / 3] 2 = 3 / 4 := by
      rw [P2M_7f5e92bb.pExp2]
      show (1 : ℝ) / 3 / ((1 - 1 / 3) * (1 - 1 / 3)) = 3 / 4
      norm_num
    have hn : (0 : ℝ) < n₁ := by exact_mod_cast h₁
    rw [q0, q1, q2, ← Real.rpow_add hn, ← Real.rpow_add hn] at hb
    have e : (3 : ℝ) / 4 + 3 / 4 + 3 / 4 = 9 / 4 := by norm_num
    rw [e] at hb
    exact hb
